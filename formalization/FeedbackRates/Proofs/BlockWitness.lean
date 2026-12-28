module

public import FeedbackRates.Proofs.Critical
public import FeedbackRates.Proofs.IntervalTest

/-!
# Removing the dominant words from the one-sided test

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Pivot
variable {A : Family 2 d} {a b : Fin d} {X Y : Word 2} {l v x y : Vec d} {σ : ℝ}

def bound (A : Family 2 d) (a b : Fin d) :=
  ∃ l v σ, l a = 1 ∧ v b = 1 ∧ |σ| = 1 ∧ supported a b v ∧
    ∀ w, 0 ≤ σ * dotProduct l ((prod (normalizedBlock A a b) w).mulVec v)

theorem Data.absorb [NeZero d] (z : Data A a b X Y x y)
    (la : l a = 1) (vb : v b = 1) (s : supported a b v)
    (t : ∀ w, 0 ≤ σ * dotProduct l ((prod (normalizedBlock A a b) w).mulVec v)) (w : Word 2) :
    0 ≤ σ * pairing A a b x y w := by
  let f (M : Mat d) := σ * dotProduct l (M.mulVec v)
  have u : Continuous f := by unfold f; fun_prop
  have k := (u.tendsto _).comp ((z.lead_lim.mul_const (D A a b w)).mul z.follow_lim)
  have e : f (Matrix.vecMulVec (axis a) x * D A a b w * Matrix.vecMulVec y (axis b)) =
      σ * pairing A a b x y w := by
    unfold f
    rw [← Matrix.mulVec_mulVec,pair_col,axis_coord,vb,one_smul,← Matrix.mulVec_mulVec,
      pair_col,dotProduct_smul,coord_axis,la,smul_eq_mul,mul_one]
    rfl
  rw [← e]
  apply ge_of_tendsto k
  filter_upwards with n
  have g := mul_nonneg (pow_nonneg (inv_pos.mpr (zero_lt_one.trans z.high)).le n)
    (t (repeatWord Y n ++ w ++ repeatWord X n))
  rw [inside_col s z.tri,append z.tri,append z.tri,(multiplicity z.tri _ _ X n).1,
    (multiplicity z.tri _ _ Y n).1] at g
  simp only [Function.comp_apply,f,lead,smul_pow,Matrix.smul_mul,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul,Matrix.mul_assoc]
  rwa [mul_left_comm]

theorem no_improvement (h : critical A a b) : F A = L A ↔ bound A a b := by
  let : NeZero d := ⟨(Nat.zero_lt_of_lt a.isLt).ne'⟩
  obtain ⟨X,Y,l,v,t⟩ := (prove_coupling d A a b h).1
  have z := given h.1 h.2.1 h.2.2.1 t
  have e := ((prove_coupling d A a b h).2 _ _ _ _ t).1
  constructor
  · intro g
    obtain ⟨σ,p,k⟩ := (Mech.not_both _).mp (fun r => g.not_lt (e.mpr r))
    exact ⟨l,v,σ,z.la,z.xb,p,z.xs,fun w => k _ ⟨w,rfl⟩⟩
  rintro ⟨x,y,σ,s,u,b',f,w⟩
  apply (F_le_L _).antisymm
  apply le_of_not_gt
  rw [e,z.sign_set,Mech.not_both]
  exact ⟨σ,b',by rintro _ ⟨P,rfl⟩; exact z.absorb s u f w P⟩

end Couple

namespace Mech

def safe (T : Family 2 3) := ∃ l v σ, Test T l v σ

theorem safe_iff {T : Family 2 3} (h : critical T 0 2) :
    F T = L T ↔ safe (normalizedBlock T 0 2) := by
  rw [Couple.no_improvement h]
  constructor
  · rintro ⟨l,v,σ,a,b,e,_,t⟩
    exact ⟨l,v,σ,a,b,e,t⟩
  rintro ⟨l,v,σ,k⟩
  exact ⟨l,v,σ,k.row,k.col,k.unit,fun i t => (t ⟨by omega,by omega⟩).elim,k.all⟩

end Mech
end FeedbackProof
end
