module

public import FeedbackRates.Proofs.PlaneCost

/-!
# Planar area and a one-step estimate for a projected image

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Plane
open Real (exp log)
variable {B : Family m 2} {c b : Vec m} {s t u r a h D ε δ : ℝ} {w v : Word m} {x : Vec 2} {n : ℕ}

def pairing (x y : Vec 2) := x 0*y 0 + x 1*y 1
def area (x y : Vec 2) := x 0*y 1 - x 1*y 0
def turn (x : Vec 2) : Vec 2 := ![-x 1,x 0]

theorem turn_norm (x : Vec 2) : eucl (turn x) = eucl x := by
  simp [eucl,turn,Fin.sum_univ_two,add_comm]

theorem lagrange (x y : Vec 2) :
    pairing x y ^ 2 + area x y ^ 2 = (eucl x * eucl y)^2 := by
  rw [mul_pow,eucl_sq,eucl_sq]
  simp only [pairing,area,Fin.sum_univ_two]
  ring

theorem pair_le (x y : Vec 2) : |pairing x y| ≤ eucl x * eucl y := by
  apply le_of_sq_le_sq _ (mul_nonneg (eucl_norm.nn _) (eucl_norm.nn _))
  rw [sq_abs,← lagrange]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem area_le (x y : Vec 2) : |area x y| ≤ eucl x * eucl y := by
  apply le_of_sq_le_sq _ (mul_nonneg (eucl_norm.nn _) (eucl_norm.nn _))
  rw [sq_abs,← lagrange]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem area_mul (P : Mat 2) (x y : Vec 2) :
    area (P.mulVec x) (P.mulVec y) = P.det * area x y := by
  simp only [area,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]; ring

theorem plane_expand (x y : Vec 2) :
    (eucl x)^2 • y = pairing x y • x + area x y • turn x := by
  rw [eucl_sq]
  ext j
  fin_cases j <;> simp [pairing,area,turn,Fin.sum_univ_two] <;> ring

theorem image_bound (Q : Mat 2) (x y : Vec 2) (px : 0 < eucl x) :
    eucl x * eucl (Q.mulVec y) ≤
      eucl y * eucl (Q.mulVec x) + |area x y| * op eucl Q := by
  apply le_of_mul_le_mul_left _ px
  calc
    _ = eucl (Q.mulVec ((eucl x)^2 • y)) := by
      rw [Matrix.mulVec_smul,eucl_norm.smul,abs_of_nonneg (sq_nonneg _),sq,mul_assoc]
    _ ≤ |pairing x y| * eucl (Q.mulVec x) +
        |area x y| * eucl (Q.mulVec (turn x)) := by
      rw [plane_expand,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        ← eucl_norm.smul,← eucl_norm.smul]
      exact eucl_norm.add _ _
    _ ≤ (eucl x*eucl y)*eucl (Q.mulVec x) + |area x y| * (op eucl Q * eucl (turn x)) :=
      add_le_add (mul_le_mul_of_nonneg_right (pair_le x y) (eucl_norm.nn _))
        (mul_le_mul_of_nonneg_left (eucl_norm.apply_le Q _) (abs_nonneg _))
    _ = _ := by rw [turn_norm]; ring

def ratio (P : Mat 2) (x : Vec 2) := op eucl P / eucl (P.mulVec x)

theorem projection {P Q : Mat 2} (hp : |P.det| = 1) (hx : eucl x = 1)
    (px : 0 < eucl (P.mulVec x)) (pQ : 0 < eucl ((Q*P).mulVec x)) :
    ratio (Q*P) x ≤ ratio P x +
      op eucl Q / (eucl (P.mulVec x)*eucl ((Q*P).mulVec x)) := by
  obtain ⟨y,hy,e⟩ := (eucl_norm.op_max (Q*P)).1
  have b := image_bound Q _ (P.mulVec y) px
  rw [area_mul,abs_mul,hp,one_mul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← e] at b
  have a := (eucl_norm.apply_le P y)
  have u := area_le x y
  rw [hx,hy,one_mul] at u
  rw [hy,mul_one] at a
  unfold ratio
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right a pQ.le,mul_le_mul_of_nonneg_right u (eucl_norm.op_nn Q)]

end Plane
end FeedbackProof
end
