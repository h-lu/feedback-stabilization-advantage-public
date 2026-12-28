module

public import FeedbackRates.Proofs.MeterPlane

/-!
# Products of returns and lower bounds for real exponents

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

def gains (N : ℝ) (n : ℕ) (P : Mat 2) :=
  P.IsUpperTriangular ∧ (2:ℝ)^n ≤ |P 0 0|^N*|P 1 1|

theorem gains.mul {a b : ℕ} (p : gains N a P) (q : gains N b Q) : gains N (a+b) (P*Q) := by
  refine ⟨p.1.mul q.1,?_⟩
  rw [diagonal_mul p.1 q.1,diagonal_mul p.1 q.1,abs_mul,abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _),mul_mul_mul_comm,pow_add]
  exact mul_le_mul p.2 q.2 (by positivity) (by positivity)

theorem gains_diag (x : ℝ) (n : ℕ) (b : 2^n ≤ |x|^N) :
    gains N n (Matrix.diagonal ![x,1]) := by
  refine ⟨?_,by simpa using b⟩
  intro i j lt
  exact Matrix.diagonal_apply_ne _ (show i ≠ j from ne_of_gt lt)

theorem gains_letter (p : 1 ≤ N) (i : Fin 3) : gains N 1 (returns i) := by
  constructor
  · intro j k lt
    fin_cases j <;> fin_cases k <;> first | exact absurd lt (by decide) | fin_cases i <;> rfl
  have t : 2 ≤ (2:ℝ)^N := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) p
  fin_cases i <;> norm_num [returns,t]

theorem all_gains (p : 1 ≤ N)
    (h : ∀ w, (2:ℝ) ^ w.length ≤ |coeff G f g w| ^ N) (w : Word (m+3)) :
    gains N w.length (comp (prod (meter G f g) w) f g) := by
  induction w using WellFounded.induction (measure (fun w : Word (m+3) => w.length)).wf with
  | h w ih =>
    obtain ⟨v,rfl|⟨i,t,rfl⟩⟩ := initial w
    · rw [run_prod,compress,runH,List.length_map]
      exact gains_diag _ _ (h v)
    rw [decompose,List.length_append,List.length_cons,
      show (runH v).length = v.length by simp [runH],Nat.add_comm]
    exact ((ih t (by change t.length < _; simp; omega)).mul (gains_letter p i)).mul
      (gains_diag _ _ (h v))

theorem comp_le (P : Mat 5) (f g : Vec 4) :
    ‖comp P f g‖ ≤ ‖(liftPlane g).transpose‖ * ‖P‖ * ‖liftPlane f‖ :=
  (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))

theorem root_le (p : 1 ≤ N) {n : ℕ} (h : gains N n P) :
    ((2:ℝ)^(1/(N+1)))^n ≤ ‖P‖ := by
  have pn : 0 < N := zero_lt_one.trans_le p
  apply (Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) (show 0 < N+1 by positivity)).mp
  have e : ((2:ℝ)^(1/(N+1)))^(N+1) = 2 := by
    rw [← Real.rpow_mul (by norm_num),one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have b (i : Fin 2) : |P i i| ≤ ‖P‖ := Matrix.norm_apply_le_linfty_opNorm P i i
  rw [← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity),e,
    Real.rpow_add_of_nonneg (norm_nonneg _) pn.le zero_le_one,Real.rpow_one]
  exact h.2.trans (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (b 0) pn.le)
    (b 1) (abs_nonneg _) (by positivity))

theorem lower (p : 1 ≤ N) (h : ∀ w, (2:ℝ) ^ w.length ≤ |coeff G f g w| ^ N) :
    (2:ℝ) ^ (1/(N+1)) ≤ L (meter G f g) := by
  by_contra! lt
  obtain ⟨s,⟨ps,σ,C,_,b⟩,l⟩ := common_below pi_norm lt
  obtain ⟨n,hn⟩ := (geometric_lt ps.le l (‖(liftPlane g).transpose‖ * C * ‖liftPlane f‖)).exists
  have r := root_le p (all_gains p h (first σ n))
  rw [length_first] at r
  have opb : ‖prod (meter G f g) (first σ n)‖ ≤ C*s^n := by
    rw [← pi_op]
    exact pi_norm.op_le _ (fun x => b x n)
  apply hn.not_ge
  refine (r.trans (comp_le _ _ _)).trans ?_
  rw [show ‖(liftPlane g).transpose‖ * C * ‖liftPlane f‖ * s^n =
    ‖(liftPlane g).transpose‖ * (C*s^n) * ‖liftPlane f‖ by ring]
  gcongr

end Meter
end FeedbackProof
end
