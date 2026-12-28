module

public import FeedbackRates.Proofs.Coupling
public import Mathlib.Tactic.Module

/-!
# The two normalized controls and their powers in dimension six

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Claus
open Pivot Couple
variable {a b : ℝ} {l z x : Vec 6} {P : Mat 6} {A : Family m 6}

abbrev firstVec := axis (0 : Fin 6)
abbrev finalVec := axis (5 : Fin 6)
def up (l : Vec 6) := Matrix.vecMulVec firstVec l
def down (z : Vec 6) := Matrix.vecMulVec z finalVec
def X (a : ℝ) (l : Vec 6) : Mat 6 := a⁻¹ • (1 + (a^2-1) • up l)
def Y (a : ℝ) (z : Vec 6) : Mat 6 := a • ((a^2)⁻¹ • (1:Mat 6) + (1-(a^2)⁻¹) • down z)

@[simp] theorem up_apply (l x : Vec 6) : (up l).mulVec x = dotProduct l x • firstVec :=
  pair_col _ _ _

@[simp] theorem down_apply (z x : Vec 6) : (down z).mulVec x = x 5 • z := by
  rw [down,pair_col,axis_coord]

@[simp] theorem top_bot : firstVec 5 = 0 := by simp [firstVec,axis]
@[simp] theorem bot_top : finalVec 0 = 0 := by simp [finalVec,axis]

theorem X_action (a : ℝ) (l x : Vec 6) :
    (X a l).mulVec x = a⁻¹ • (x + ((a^2-1)*dotProduct l x) • firstVec) := by
  rw [X,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,up_apply,smul_smul]

theorem Y_action (a : ℝ) (z x : Vec 6) :
    (Y a z).mulVec x = a • ((a^2)⁻¹ • x + ((1-(a^2)⁻¹)*x 5) • z) := by
  rw [Y,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,down_apply,smul_smul]

theorem up_idem (h : l 0 = 1) : up l * up l = up l := by
  change up l * Matrix.vecMulVec firstVec l = _
  rw [Matrix.mul_vecMulVec,up_apply,coord_axis,h,one_smul]
  rfl

theorem down_idem (h : z 5 = 1) : down z * down z = down z := by
  change down z * Matrix.vecMulVec z finalVec = _
  rw [Matrix.mul_vecMulVec,down_apply,h,one_smul]
  rfl

theorem run_up (h : l 0 = 1) (b : ℝ) (n : ℕ) :
    ((1:Mat 6) + (b-1) • up l)^n = 1 + (b^n-1) • up l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,up_idem h,smul_smul,pow_succ]
    module

theorem run_down (h : z 5 = 1) (b : ℝ) (n : ℕ) :
    (b • (1:Mat 6) + (1-b) • down z)^n =
      (b^n) • (1:Mat 6) + (1-b^n) • down z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,down_idem h]
    module

theorem X_pow (h : l 0 = 1) (a : ℝ) (n : ℕ) :
    (X a l)^n = (a⁻¹)^n • (1 + ((a^2)^n-1) • up l) := by
  rw [X,smul_pow,run_up h]

theorem Y_pow (h : z 5 = 1) (a : ℝ) (n : ℕ) :
    (Y a z)^n = a^n • ((((a^2)^n)⁻¹) • (1:Mat 6) + (1-((a^2)^n)⁻¹) • down z) := by
  rw [Y,smul_pow,run_down h,inv_pow]

end Claus
end FeedbackProof
end
