module

public import FeedbackRates.Proofs.ClockTaylor

/-!
# An exact formula for multiplication by the integer label on a cyclic Cauchy matrix

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

def carrier (n : ℕ) (x : ℝ) := cyclic n (primitive n) (exp (x/n):ℂ)

def angle (x : ℝ) (i j : Fin n) : ℂ :=
  ((x:ℂ) + theta*((j.val:ℂ)-i.val))/n

theorem is_primitive (p : 0 < n) : IsPrimitiveRoot (primitive n) n :=
  Complex.isPrimitiveRoot_exp _ p.ne'

theorem root_power (p : 0 < n) (x : ℝ) : (exp (x/n):ℂ)^n = exp x := by
  rw [← Complex.ofReal_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity)]

theorem exp_angle (x : ℝ) (i j : Fin n) :
    Complex.exp (angle x i j) =
      (primitive n ^ i.val)⁻¹ * (exp (x/n):ℂ) * primitive n ^ j.val := by
  change _ = (Complex.exp (theta/n) ^ i.val)⁻¹ * _ * Complex.exp (theta/n) ^ j.val
  rw [Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_natCast,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_neg,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold angle
  ring

theorem angle_power (p : 0 < n) (x : ℝ) (i j : Fin n) :
    Complex.exp (angle x i j)^n = (exp x:ℂ) := by
  rw [exp_angle,mul_pow,mul_pow,inv_pow,root_power p,pow_right_comm (primitive n) i.val,
    pow_right_comm (primitive n) j.val,(is_primitive p).pow_eq_one,one_pow,one_pow,
    inv_one,one_mul,mul_one]

theorem angle_ne (p : 0 < n) (b : x ≠ 0) (i j : Fin n) :
    angle x i j ≠ 0 := by
  intro h
  have t := angle_power p x i j
  rw [h,Complex.exp_zero,one_pow,eq_comm,Complex.ofReal_eq_one,Real.exp_eq_one_iff] at t
  exact b t

theorem carrier_entry (p : 0 < n) (b : x ≠ 0) (i j : Fin n) :
    carrier n x i j * ((j.val:ℂ) + x / theta - i.val) =
      ((exp x:ℂ) - 1) / theta * regular (angle x i j) := by
  have h : (exp (x/n):ℂ) ^ n ≠ 1 := by
    rwa [root_power p,Ne,Complex.ofReal_eq_one,Real.exp_eq_one_iff]
  rw [carrier,geometric (is_primitive p).pow_eq_one h,root_power p,← exp_angle,
    regular_of_ne (angle_ne p b i j)]
  generalize Complex.exp (angle x i j) - 1 = z
  unfold angle
  have t := theta_ne
  field_simp
  ring

theorem carrier_bound (p : 0 < n) (x : ℝ) : bounded (carrier n x) |x| := by
  intro i j
  rw [carrier,cyclic,of_apply]
  apply (norm_sum_le _ _).trans
  have q : 0 < (n:ℝ) := by exact_mod_cast p
  apply (Finset.sum_le_card_nsmul _ _ (exp |x| / n) ?_).trans
  · rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ q.ne']
  intro l _
  rw [norm_div,norm_pow,norm_mul,norm_mul,norm_inv,norm_pow,norm_pow,
    (is_primitive p).norm'_eq_one p.ne',one_pow,one_pow,inv_one,one_mul,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,← Real.exp_nat_mul,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ q.le
  rw [Real.exp_le_exp,mul_div_assoc',div_le_iff₀ q,mul_comm |x|]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast l.isLt.le) (abs_nonneg _))

end Clock

end Kummer
end FeedbackProof
end
