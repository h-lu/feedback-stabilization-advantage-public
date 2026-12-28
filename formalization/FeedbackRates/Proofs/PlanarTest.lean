module

public import FeedbackRates.Proofs.InvariantLine

/-!
# The two critical eigenvectors from the affine fixed points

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

def row (P : Mat 2) : Vec 2 := ![1,-center P]

theorem normalized (h : upper B) (i) :
    normalizedBlock B 0 1 i = !![newSlope (B i), B i 0 1 / B i 1 1; 0, B i 1 1 / B i 1 1] := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [normalizedBlock,newSlope,h i 1 0 (by decide)]

theorem eigen (g : regular B) (h : upper B) (c : crossing B) (i) :
    Matrix.vecMul (row (B i)) (normalizedBlock B 0 1 i) = newSlope (B i) • row (B i) ∧
    (normalizedBlock B 0 1 i).mulVec (point (center (B i))) = point (center (B i)) := by
  have n := nz g h i 1
  have t := different c i
  rw [normalized h,div_self n]
  constructor <;> ext j <;> fin_cases j <;>
    simp [row,point,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_two,center,newSlope] <;>
    field_simp <;> ring

theorem sq_diag (h : upper B) (i) :
    prod (normalizedBlock B 0 1) [i,i] 0 0 = newSlope (B i)^2 := by
  simp [normalized h,Matrix.mul_apply,Fin.sum_univ_two,sq]

theorem planar_data (g : regular B) (h : upper B) (c : crossing B) :
    signData B 0 1 [0,0] [1,1] (row (B 0)) (point (center (B 1))) := by
  have m (w) : dominant B 0 1 w := by
    intro j x y
    fin_cases j <;> contradiction
  have z : newSlope (B 1) ≠ 0 := div_ne_zero (nz g h _ _) (nz g h _ _)
  refine ⟨m _,m _,?_,?_,?_,?_,rfl,?_,rfl⟩
  · rw [sq_diag h,← sq_abs]
    exact one_lt_pow₀ (slope_high g h c) (by decide)
  · rw [sq_diag h]
    exact sq_pos_of_ne_zero z
  · rw [sq_diag h,← sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) (slope_low g h c) (by decide)
  · rw [sq_diag h,prod_cons,prod_cons,prod_nil,Matrix.one_mul,← Matrix.vecMul_vecMul,
      (eigen g h c 0).1,Matrix.smul_vecMul,(eigen g h c 0).1,smul_smul,sq]
  rw [prod_cons,prod_cons,prod_nil,Matrix.one_mul,← Matrix.mulVec_mulVec,
    (eigen g h c 1).2,(eigen g h c 1).2]

theorem suffices_cross (g : regular B) (h : upper B) (c : crossTest B) :
    F B < L B := by
  obtain ⟨a,b,⟨i,t⟩⟩ := c
  have z := (prove_coupling _ _ _ _ (critical_cross g h a)).2 _ _ _ _ (planar_data g h a)
  apply (z.2 ⟨i,(sign g h _).1.mpr t⟩).mpr
  refine ⟨_,⟨[],rfl⟩,?_⟩
  simpa [row,point,dotProduct,Fin.sum_univ_two,sub_eq_add_neg] using sub_ne_zero.mpr (centers h a b)

theorem test (g : regular B) (h : upper B) :
    F B < L B ↔ ∃ σ : Equiv.Perm (Fin 2), crossTest (B ∘ σ) := by
  refine ⟨strict_cross g h,?_⟩
  rintro ⟨σ,c⟩
  obtain ⟨x,y⟩ := reindex (A := B) σ
  rw [← x,← y]
  exact suffices_cross (rep_reg g σ) (rep_tri h σ) c

end Line
end FeedbackProof
end
