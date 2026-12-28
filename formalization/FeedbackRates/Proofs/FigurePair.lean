module

public import FeedbackRates.Proofs.SplitTest
public import FeedbackRates.Proofs.Elliptic

/-!
# The two pairs in the split example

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

def B := duo !![4/5, -3/5; 3/5, 4/5] !![0, -2; 1/2, 0]
def A := duo (B 0) ((4 : ℝ) • B 1)

theorem orth : (B 0).transpose * B 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B,duo,Matrix.mul_apply,Fin.sum_univ_two]

theorem det (i : Fin 2) : (B i).det = 1 := by
  fin_cases i <;> norm_num [B,duo,Matrix.det_fin_two]

theorem unit : unimod B := fun i => by rw [det,abs_one]

theorem tr : (B 0).trace = 8/5 := by norm_num [B,duo,Matrix.trace_fin_two]

theorem nonintegral : ¬ IsIntegral ℤ (B 0).trace := by
  intro f
  obtain ⟨n,e⟩ := Rot.integral_rat ⟨8/5,by rw [tr]; norm_num⟩ f
  rw [tr] at e
  have l : (1:ℤ) < n := by exact_mod_cast (show (1:ℝ) < n by linarith)
  have u : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by linarith)
  omega

theorem infinite_order (n : ℕ) (p : 0 < n) : B 0 ^ n ≠ 1 :=
  fun h => nonintegral (Rot.finite_trace orth (det 0) p h)

theorem b_square : B 1 ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B,duo,sq,Matrix.mul_apply,Fin.sum_univ_two]

theorem preserves (x : Vec 2) : eucl ((B 0).mulVec x) = eucl x :=
  Rot.isometry orth (det 0) _

theorem expands (i : Fin 2) (x : Vec 2) : eucl x ≤ eucl ((A i).mulVec x) := by
  fin_cases i
  · exact (preserves _).ge
  apply le_of_sq_le_sq _ (eucl_norm.nn _)
  norm_num [eucl_sq,A,B,duo,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

theorem small (x : Vec 2) (hx : eucl x = 1) :
    ∃ n : ℕ, eucl ((B 1).mulVec ((B 0 ^ n).mulVec x)) < 1 := by
  have c : Continuous (fun x : Vec 2 => eucl ((B 1).mulVec x)) :=
    eucl_norm.continuous.comp (continuous_const.matrix_mulVec continuous_id)
  have h : eucl ((B 1).mulVec (axis 0)) < 1 := by
    have e : (B 1).mulVec (axis 0) = (1/2:ℝ) • axis 1 := by
      ext i
      fin_cases i <;> norm_num [B,duo,axis,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rw [e,eucl_norm.smul,eucl_axis]
    norm_num
  exact Rot.orbit orth (det 0) infinite_order hx (eucl_axis 0)
    ((c.tendsto _).eventually (gt_mem_nhds h))

theorem contraction : F B < 1 := by
  apply (F_iff eucl_norm zero_lt_one).mpr
  intro x hx
  obtain ⟨n,h⟩ := small _ hx
  refine ⟨repeatWord [0] n ++ [1],by simp,?_⟩
  simpa only [one_pow,prod_append,prod_repeat,prod_cons,prod_nil,Matrix.one_mul,
    ← Matrix.mulVec_mulVec] using h

theorem rates : F A = 1 ∧ L A = 1 := by
  have lo : 1 ≤ F A := by
    have h (w : Word 2) (x : Vec 2) : eucl x ≤ eucl ((prod A w).mulVec x) := by
      induction w generalizing x with
      | nil => simp
      | cons i w ih =>
        rw [prod_cons,← Matrix.mulVec_mulVec]
        exact (expands i x).trans (ih _)
    apply (le_F_iff eucl_norm zero_le_one).mpr
    refine ⟨axis 0,eucl_axis 0,fun w _ => ?_⟩
    rw [one_pow]
    exact (eucl_axis 0).ge.trans (h _ _)
  have hi : L A ≤ 1 := by
    have b := L_pow A eucl_norm [0]
    simp only [List.length_singleton,pow_one,prod_cons,prod_nil,Matrix.one_mul] at b
    exact b.trans (eucl_norm.op_le (B 0) fun x => by rw [preserves,one_mul])
  exact ⟨((F_le_L _).trans hi).antisymm lo,hi.antisymm (lo.trans (F_le_L _))⟩

end Figure
end FeedbackProof
end
