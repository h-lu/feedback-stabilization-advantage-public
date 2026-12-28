module

public import FeedbackRates.Proofs.CasoratianExponential

/-!
# Uniform truncation error after removing the local exponential

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {D A l i j : ℕ} {R S : ℝ} {f g : ℂ[X]}
variable {x y : ℝ} {E : ℕ}
open Kummer.Estimate (trunc trunc_bound trunc_tail)

theorem factor (b : |x| ≤ B) (k : ℕ) : ‖(x:ℂ)^k / k.factorial‖ ≤ exp B := by
  rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  exact (Real.pow_div_factorial_le_exp _ (abs_nonneg _) k).trans (Real.exp_le_exp.mpr b)

theorem series_error (b : |x| ≤ B) (w : |x*m| ≤ R) (s : 0 ≤ σ) (e : J ≤ E) :
    small J (B+(exp σ*R-σ*((E:ℝ)-J)))
      (C (exp (x*m):ℂ) * series J x - taylor (m:ℂ) (series E x)) := by
  intro k h
  rw [coeff_sub,coeff_C_mul,series_read _ h,series_shift _ _ (by omega),
    mul_comm (exp (x*m):ℂ),← mul_sub,norm_mul,Real.exp_add]
  refine mul_le_mul (factor b _) ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (trunc_tail s _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [Nat.cast_sub (by omega : k ≤ E)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left w (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr h.le) _) s)

def approx (E J : ℕ) (x : ℝ) (m : ℕ) (f : ℂ[X]) :=
  series J (-x) * taylor (m:ℂ) (series E x * f)

theorem cancel_mul (x : ℝ) (h : k < J) (f : ℂ[X]) :
    (series J (-x) * series J x * f).coeff k = f.coeff k := by
  refine Eq.trans ?_ (congrArg (fun g : ℂ[X] => g.coeff k) (one_mul f))
  rw [coeff_mul]
  rw [coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro i u
  have y := Finset.mem_antidiagonal.mp u
  rw [cancel _ (by omega)]

theorem error (b : |x| ≤ B) (w : |x*m| ≤ R) (s : 0 ≤ σ) (e : J ≤ E)
    (u : small J H (taylor (m:ℂ) f)) (h : k < J) :
    ‖(exp x:ℂ)^m * (taylor (m:ℂ) f).coeff k - (approx E J x m f).coeff k‖ ≤
      exp (2*B + exp σ*R + H + 2*J - σ*((E:ℝ)-J)) := by
  have a : small J B (series J (-x)) := by
    intro l hl
    rw [series_read _ hl]
    exact factor (by rwa [abs_neg]) l
  have y := ((a.mul (series_error b w s e)).mul u) k h
  rw [mul_sub,sub_mul,← mul_assoc _ _ (series J x),mul_comm _ (C _),
    mul_assoc (C _),mul_assoc (C _),mul_assoc (series J (-x)) (taylor _ _) (taylor _ f),
    ← taylor_mul,coeff_sub,coeff_C_mul,cancel_mul _ h, mul_comm x,Real.exp_nat_mul,
    Complex.ofReal_pow] at y
  refine y.trans_eq ?_
  congr 1
  ring

end LogMatrix.Casoratian
end FeedbackProof
end
