module

public import FeedbackRates.Proofs.Crossing

/-!
# Projective coordinates for affine actions on a line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Line
open Real (exp log)
open Tri
variable {A : Family m 2} {B : Family 2 2} {P Q : Mat 2} {i j : Fin m}
  {p q x y t s u v : ℝ} {r : Fin 2 → Vec k}

def center (P : Mat 2) := P 0 1 / (P 1 1 - P 0 0)

theorem high (c : crossing B) : |B 0 1 1| < |B 0 0 0| :=
  (le_max_right _ _).trans_lt c.1
theorem low (c : crossing B) : |B 1 0 0| < |B 1 1 1| :=
  (le_max_right _ _).trans_lt c.2

theorem different (c : crossing B) (i : Fin 2) : B i 1 1 - B i 0 0 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  fin_cases i
  · exact (high c).ne (congrArg abs h)
  exact (low c).ne (congrArg abs h.symm)

theorem centers (h : upper B) (c : crossing B) (e : ¬ Commute (B 0) (B 1)) :
    center (B 1) ≠ center (B 0) := by
  intro z
  rw [center,center,div_eq_div_iff (different c 1) (different c 0)] at z
  apply e
  show B 0 * B 1 = B 1 * B 0
  ext i j
  have t (k) : B k 1 0 = 0 := h k 1 0 (by decide)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,t] <;> linarith

theorem sign (g : regular A) (h : upper A) (i : Fin m) :
    (newSlope (A i) < 0 ↔ (A i).det < 0) ∧
      (0 < newSlope (A i) ↔ 0 < (A i).det) := by
  have e : newSlope (A i) * A i 1 1 ^ 2 = (A i).det := by
    rw [newSlope,Matrix.det_fin_two,h i 1 0 (by decide),mul_zero,sub_zero,
      sq,← mul_assoc,div_mul_cancel₀ _ (nz g h i 1)]
  have s := sq_pos_of_ne_zero (nz g h i 1)
  rw [← e]
  exact ⟨by simpa using (mul_lt_mul_iff_left₀ s (b := newSlope (A i)) (c := 0)).symm,
    by simpa using (mul_lt_mul_iff_left₀ s (b := 0) (c := newSlope (A i))).symm⟩

theorem slope_high (g : regular B) (h : upper B) (c : crossing B) :
    1 < |newSlope (B 0)| := by
  rw [newSlope,abs_div,one_lt_div (abs_pos' g h _ _)]
  exact high c

theorem slope_low (g : regular B) (h : upper B) (c : crossing B) :
    |newSlope (B 1)| < 1 := by
  rw [newSlope,abs_div,div_lt_one (abs_pos' g h _ _)]
  exact low c

theorem choose_chart (g : regular B) (h : upper B) (c : crossing B)
    (e : ¬ Commute (B 0) (B 1)) :
    ∃ s u : ℝ, s ≠ 0 ∧ newOffset (B 0) s u = 0 ∧ newOffset (B 1) s u = 1 := by
  have k (i) (s u : ℝ) :
      newOffset (B i) s u = (1-newSlope (B i)) * (s * center (B i) + u) := by
    have a := different c i
    have b := nz g h i 1
    unfold newOffset newSlope center
    field_simp
  have a : 1 - newSlope (B 1) ≠ 0 := sub_ne_zero.mpr fun z =>
    (slope_low g h c).ne ((congrArg abs z.symm).trans abs_one)
  have b := sub_ne_zero.mpr (centers h c e)
  let s := ((1-newSlope (B 1)) * (center (B 1) - center (B 0)))⁻¹
  refine ⟨s,-(s*center (B 0)),inv_ne_zero (mul_ne_zero a b),?_,?_⟩
  · rw [k,add_neg_cancel,mul_zero]
  rw [k,← sub_eq_add_neg,← mul_sub,mul_left_comm]
  exact inv_mul_cancel₀ (mul_ne_zero a b)

def view (A : Family m 2) (s u : ℝ) (i : Fin m) :=
  !![A i 0 0, s*A i 0 1 + (A i 1 1 - A i 0 0)*u; 0, A i 1 1]

theorem view_rates [NeZero m] (h : upper A) (p : s ≠ 0) (u : ℝ) :
    F A = F (view A s u) ∧ L A = L (view A s u) := by
  let P : Mat 2 := !![s,u;0,1]
  apply similar (P := P) (by simp [P,Matrix.det_fin_two,p])
  intro i
  ext j k
  have e := h i 1 0 (by decide)
  fin_cases j <;> fin_cases k <;> simp [P,view,Matrix.mul_apply,Fin.sum_univ_two,e] <;> ring

theorem action (g : regular A) (h : upper A) (i) (s u t : ℝ) :
    (view A s u i).mulVec (point t) =
      A i 1 1 • point (newSlope (A i)*t + newOffset (A i) s u) := by
  have n := nz g h i 1
  ext j
  fin_cases j <;> simp [view,Matrix.mulVec,point,dotProduct,Fin.sum_univ_two,newOffset,newSlope]
  field_simp

theorem axis_action (A : Family m 2) (i) (s u : ℝ) :
    (view A s u i).mulVec (axis 0) = A i 0 0 • axis 0 := by
  ext j
  fin_cases j <;> simp [view,axis,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

end Line
end FeedbackProof
end
