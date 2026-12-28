module

public import FeedbackRates.Proofs.FigurePair

/-!
# Uniform power bounds and both limiting frequencies in the example

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Figure
open Real (exp log)
open Split
variable {θ : Weight 1} {z t h : ℝ}

theorem neg (x : Vec 2) : eucl (-x) = eucl x := by
  simpa using eucl_norm.smul (-1) x

theorem powers :
    ∃ C : ℝ, 0 < C ∧ ∀ i (n : ℕ) x, eucl ((B i ^ n).mulVec x) ≤ C * eucl x := by
  let C := max 1 (op eucl (B 1))
  have hi : 1 ≤ C := le_max_left _ _
  refine ⟨C,zero_lt_one.trans_le hi,fun i n x => ?_⟩
  have h : eucl x ≤ C * eucl x := le_mul_of_one_le_left (eucl_norm.nn _) hi
  fin_cases i
  · change eucl ((B 0 ^ n).mulVec x) ≤ _
    induction n with
    | zero => simpa using h
    | succ n ih => rwa [pow_succ',← Matrix.mulVec_mulVec,preserves]
  change eucl ((B 1 ^ n).mulVec x) ≤ _
  induction n using Nat.twoStepInduction with
  | zero => simpa using h
  | one =>
    rw [pow_one]
    exact (eucl_norm.apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (eucl_norm.nn _))
  | more n ih _ =>
    rwa [pow_add,b_square,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mulVec,neg]

theorem determinant : (A 1).det = 4^2 := by
  change ((4:ℝ) • B 1).det = _
  rw [Matrix.det_smul,Fintype.card_fin,det,mul_one]

theorem regularA : regular A := by
  intro i
  fin_cases i
  · exact (det 0).symm ▸ (one_ne_zero : (1:ℝ) ≠ 0)
  · change (A 1).det ≠ 0
    rw [determinant]
    norm_num

theorem cost0 : costs A 0 = 0 := by
  change log |(B 0).det| / 2 = 0
  simp [det]

theorem cost1 : costs A 1 = log 4 := by
  rw [costs,determinant,abs_of_pos (by norm_num : (0:ℝ) < 4^2),Real.log_pow]
  norm_num

theorem normalize : normal A = B := by
  ext1 i
  fin_cases i
  · change exp (-costs A 0) • B 0 = B 0
    simp [cost0]
  change exp (-costs A 1) • (4:ℝ) • B 1 = B 1
  rw [cost1,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<4),inv_smul_smul₀ (by norm_num)]

theorem repeat_endpoint (w : Word 2) (n : w ≠ [])
    (h : ∀ x, eucl ((prod B w).mulVec x) = eucl x) :
    frequency w ∈ balanced B := by
  have e : op eucl (prod B w) = 1 := (eucl_norm.op_le _ fun x => by rw [h,one_mul]).antisymm
    (unimod_op unit _)
  apply Balance.of_near unit
  intro ε p
  exact ⟨w,n,by simpa [Balance.thin,distortion,e] using mul_nonneg p.le (Plane.length_pos n).le,
    sub_lt_self _ p,lt_add_of_pos_right _ p⟩

theorem ends : endpoints B 0 1 := by
  apply Balance.endpoints_of unit _ _ Balance.subset
  · have h := repeat_endpoint [0] (by simp) (by
      simp only [prod_cons,prod_nil,Matrix.one_mul]; exact preserves)
    simpa [frequency] using h
  have h := repeat_endpoint [1,1] (by simp) (by
    simp only [prod_cons,prod_nil,Matrix.one_mul,← sq,b_square,Matrix.neg_mulVec,neg,Matrix.one_mulVec]
    exact fun _ => trivial)
  norm_num [frequency] at h
  exact h

end Figure
end FeedbackProof
end
