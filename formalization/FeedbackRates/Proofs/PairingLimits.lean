module

public import FeedbackRates.Proofs.OneTransition

/-!
# Affine pairing limits under normalized powers of the same two words

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace One
open Couple Pivot
variable {A : Family 2 d} {a b : Fin d} {u : Slot 2 d} {w X Y : Word 2}
  {l x : Vec d} {s t : ℝ}

def approximant (A : Family 2 d) (a b : Fin d) (X Y w : Word 2) (n : ℕ) :=
  ((ratio A a b X)⁻¹)^n * D A a b (repeatWord Y n ++ w ++ repeatWord X n) a b

theorem converges [NeZero d] (z : Data A a b X Y l x) (w : Word 2) :
    Tendsto (approximant A a b X Y w) atTop (𝓝 (pairing A a b l x w)) := by
  have e := entry_lim.mp ((z.lead_lim.mul_const (D A a b w)).mul z.follow_lim) a b
  have t : (Matrix.vecMulVec (axis a) l * D A a b w * Matrix.vecMulVec x (axis b)) a b =
      pairing A a b l x w := by
    rw [Matrix.mul_vecMulVec,← Matrix.mulVec_mulVec,pair_col]
    simp [Matrix.vecMulVec,pairing,axis]
  rw [t] at e
  apply e.congr'
  filter_upwards with n
  simp only [approximant,Couple.append z.tri,(Couple.multiplicity z.tri a b X n).1,
    (Couple.multiplicity z.tri a b Y n).1,
    lead,smul_pow,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]

theorem affine_pairing [NeZero d] (h : u.2.1 < u.2.2) (g : upper A)
    {l v : ℝ → Vec d} (z : ∀ t, Data (put A u t) a b X Y (l t) (v t)) (w : Word 2) (t : ℝ) :
    pairing (put A u t) a b (l t) (v t) w =
      (1-t)*pairing (put A u 0) a b (l 0) (v 0) w + t*pairing (put A u 1) a b (l 1) (v 1) w := by
  apply tendsto_nhds_unique (converges (z t) w)
  apply (((converges (z 0) w).const_mul (1-t)).add ((converges (z 1) w).const_mul t)).congr'
  filter_upwards with n
  simp only [approximant,ratio,same_word h g]
  rw [normalized_affine h g t]
  ring

def side (f : Word 2 → ℝ → ℝ) := {t | ∀ w, 0 ≤ f w t}

theorem side_interval {f : Word 2 → ℝ → ℝ}
    (h : ∀ w t, f w t = (1-t)*f w 0+t*f w 1) :
    IsClosed (side f) ∧ (side f).OrdConnected := by
  constructor
  · have c (w) : Continuous (f w) := by
      rw [show f w = fun t => (1-t)*f w 0+t*f w 1 from funext (h w)]
      fun_prop
    have e : side f = ⋂ w, {t | 0 ≤ f w t} := by ext; simp [side]
    rw [e]
    exact isClosed_iInter fun w => isClosed_le continuous_const (c w)
  apply Convex.ordConnected
  intro x a y b r s p q e w
  have v : f w (r • x + s • y) = r * f w x + s * f w y := by
    simp only [smul_eq_mul]
    rw [h w (r*x+s*y),h w x,h w y]
    linarith only [congrArg (fun z => z*f w 0) e]
  rw [v]
  exact add_nonneg (mul_nonneg p (a _)) (mul_nonneg q (b _))


theorem intervals (c : critical A a b) (h : u.2.1 < u.2.2) :
    ∃ I J : Set ℝ, IsClosed I ∧ IsClosed J ∧ I.OrdConnected ∧ J.OrdConnected ∧
      {t | F (put A u t) = L (put A u t)} = I ∪ J := by
  let : NeZero d := ⟨(Nat.zero_lt_of_lt a.isLt).ne'⟩
  obtain ⟨X,Y,l,x,m⟩ := (prove_coupling d A a b c).1
  choose g v p using new_data h c (given c.1 c.2.1 c.2.2.1 m)
  have z (t) := given (critical_put h c t).1 (triangular h c.2.1 t) c.2.2.1 (p t)
  let f (w : Word 2) (t : ℝ) := pairing (put A u t) a b (g t) (v t) w
  have a' : ∀ w t, f w t = (1-t)*f w 0+t*f w 1 := affine_pairing h c.2.1 z
  obtain ⟨ci,oi⟩ := side_interval a'
  obtain ⟨cj,oj⟩ := side_interval (f := fun w t => -f w t) (fun w t => by
    rw [a' w t]; ring)
  refine ⟨_,_,ci,cj,oi,oj,Set.ext fun t => ?_⟩
  have e := ((prove_coupling _ _ _ _ (critical_put h c t)).2 _ _ _ _ (p t)).1
  rw [(z t).sign_set] at e
  have b : F (put A u t) = L (put A u t) ↔ ¬ bothSigns (Set.range fun w => f w t) := by
    rw [← show F (put A u t) < L (put A u t) ↔ bothSigns (Set.range fun w => f w t) from e]
    exact ⟨fun r => r.not_lt,fun k => (F_le_L _).antisymm (le_of_not_gt k)⟩
  simp only [Set.mem_ofPred_eq,b,side,Set.mem_union,bothSigns,neg_nonneg]
  rw [not_and_or]
  simp

end One
end FeedbackProof
end
