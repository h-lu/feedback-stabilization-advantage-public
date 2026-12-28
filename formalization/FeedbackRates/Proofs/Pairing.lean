module

public import FeedbackRates.Proofs.BalanceLaw

/-!
# Invariant pairing signs and a negative diagonal ratio

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

def pairing (A : Family 2 d) (a b : Fin d) (l x : Vec d) (w : Word 2) :=
  dotProduct l ((D A a b w).mulVec x)

namespace Data
variable (z : Data A a b X Y l x)
include z

theorem sign_set : signs A a b l x = Set.range (pairing A a b l x) := by
  simp only [signs,inside_col z.xs z.tri]
  rfl

theorem lead_lim [NeZero d] :
    Tendsto (fun n : ℕ => (lead A a b X)^n) atTop (𝓝 (Matrix.vecMulVec (axis a) l)) :=
  left_limit (scalar_upper _ (D_upper z.tri _ _ _)) (lead_diag z.reg z.tri z.dx z.high)
    (lead_col z.reg z.tri _ _ _) z.left z.la

theorem follow_lim [NeZero d] :
    Tendsto (fun n : ℕ => (D A a b Y)^n) atTop (𝓝 (Matrix.vecMulVec x (axis b))) :=
  right_limit (D_upper z.tri _ _ _) (tail_diag z.reg z.tri z.dy z.pos z.low)
    (row_b z.reg z.tri _ _ _) z.right z.xb

theorem one_side (h : ¬ bothSigns (signs A a b l x)) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ w, 0 ≤ s * pairing A a b l x w := by
  rw [z.sign_set,bothSigns] at h
  by_cases n : ∃ w, pairing A a b l x w < 0
  · obtain ⟨w,e⟩ := n
    exact ⟨-1,by norm_num,fun v => by
      have a : pairing A a b l x v ≤ 0 :=
        le_of_not_gt fun t => h ⟨⟨_,⟨w,rfl⟩,e⟩,⟨_,⟨v,rfl⟩,t⟩⟩
      linarith⟩
  push Not at n
  exact ⟨1,abs_one,by simpa⟩

theorem off_sign [NeZero d] (bound : ∀ w, 0 ≤ s * pairing A a b l x w) (w v : Word 2) :
    0 ≤ ratio A a b v * (s * pairing A a b l x w) := by
  let f : Mat d → ℝ := fun P =>
    s * dotProduct l ((D A a b v * P * D A a b w).mulVec x)
  have cf : Continuous f := by unfold f; fun_prop
  have e : 0 ≤ f (Matrix.vecMulVec (axis a) l) := ge_of_tendsto ((cf.tendsto _).comp z.lead_lim) (by
    apply Eventually.of_forall
    intro n
    have p : 0 < ratio A a b X := zero_lt_one.trans z.high
    have m := mul_nonneg (pow_nonneg (inv_pos.mpr p).le n) (bound (w ++ repeatWord X n ++ v))
    rw [pairing,append z.tri,append z.tri,(multiplicity z.tri _ _ _ _).1] at m
    simp only [Function.comp_apply,f,lead,smul_pow,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    rwa [mul_left_comm,Matrix.mul_assoc])
  simp only [f,← Matrix.mulVec_mulVec,pair_col,Matrix.mulVec_smul,col_a z.tri,dotProduct_smul,
    smul_eq_mul,coord_axis,z.la,mul_one] at e
  unfold pairing
  linarith

theorem negative [NeZero d] (neg : ∃ i, A i a a / A i b b < 0) :
    bothSigns (signs A a b l x) ↔ ∃ t ∈ signs A a b l x, t ≠ 0 := by
  constructor
  · rintro ⟨⟨t,h,n⟩,_⟩
    exact ⟨t,h,n.ne⟩
  intro b'
  by_contra no
  obtain ⟨s,p,bound⟩ := z.one_side no
  obtain ⟨i,hi⟩ := neg
  rw [z.sign_set] at b'
  obtain ⟨_,⟨w,rfl⟩,u⟩ := b'
  have e : ratio A a b [i] < 0 := by simpa [ratio] using hi
  have f := (bound w).lt_of_ne (mul_ne_zero (abs_pos.mp (p ▸ zero_lt_one)) u).symm
  exact (mul_neg_of_neg_of_pos e f).not_ge (z.off_sign bound w _)

end Data

end Couple
end FeedbackProof
end
