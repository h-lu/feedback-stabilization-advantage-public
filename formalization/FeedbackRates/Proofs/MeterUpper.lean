module

public import FeedbackRates.Proofs.MeterGain

/-!
# Upper bounds from repeated low-cost returns

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Meter
open scoped Matrix.Norms.Operator
variable {G : Family m 4} {f g : Vec 4} {w : Word (m+3)} {P Q : Mat 2} {N : ℝ}

theorem power_rect {a b : ℕ} (P : Matrix (Fin a) (Fin b) ℝ) (Q : Matrix (Fin b) (Fin a) ℝ)
    (n : ℕ) : (P * Q)^(n+1) = P * (Q*P)^n * Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    simp only [Matrix.mul_assoc]

theorem rectangular [NeZero k] [NeZero m] [NeZero d] (A : Family m d) {w : Word m}
    (P : Matrix (Fin d) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin d) ℝ)
    (e : prod A w = P * Q) : L A ^ w.length ≤ ‖Q * P‖ := by
  by_contra! lt
  let t := L A ^ w.length
  have pt := (norm_nonneg _).trans_lt lt
  obtain ⟨n,hn⟩ := (geometric_lt (norm_nonneg _) lt (‖P‖ * ‖Q‖ / t)).exists
  rw [div_mul_eq_mul_div,div_lt_iff₀ pt] at hn
  have b := L_pow A pi_norm (repeatWord w (n+1))
  rw [repeat_length,pow_mul,prod_repeat,e,power_rect,pi_op,pow_succ] at b
  apply hn.not_ge
  refine (b.trans (Matrix.linfty_opNorm_mul _ _)).trans ?_
  rw [mul_right_comm ‖P‖]
  exact mul_le_mul_of_nonneg_right ((Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))) (norm_nonneg _)

theorem upper_bound (G : Family m 4) (f g : Vec 4) (w : Word m) :
    L (meter G f g) ≤ root (w.length + 1) (max 2 |coeff G f g w|) := by
  let t : Word (m+3) := runH w ++ [J 0]
  let P := liftPlane f
  let Q := returns 0 * (liftPlane g).transpose * prod (H G) w
  have e : prod (meter G f g) t = P * Q := by
    unfold t
    rw [prod_append,prod_cons,prod_nil,Matrix.one_mul,right,run_prod]
    simp only [P,Q,Matrix.mul_assoc]
  have z : Q * P = Matrix.diagonal ![coeff G f g w,2] := by
    have e' : Q * P = returns 0 * comp (prod (H G) w) f g := by
      simp only [P,Q,comp,Matrix.mul_assoc]
    rw [e',compress]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [returns,Matrix.diagonal_apply,Matrix.mul_apply]
  have u := rectangular _ P Q e
  rw [z,Matrix.linfty_opNorm_diagonal,show t.length = w.length + 1 by simp [t,runH]] at u
  apply (le_root (by positivity) (L_nn _) (Nat.succ_pos _)).mpr
  refine u.trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  intro i
  fin_cases i <;> norm_num

end Meter
end FeedbackProof
end
