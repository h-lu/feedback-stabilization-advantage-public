module

public import FeedbackRates.Proofs.ClockCarry

/-!
# Choosing the accuracy of the test independently of the field of the radicals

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

theorem decay (a : 0 < σ) (B : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => B*n^k * exp (-(σ*n))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop a)
  have u := h.const_mul (B/σ^k)
  rw [mul_zero] at u
  refine u.congr (fun n => ?_)
  simp only [Function.comp_apply,mul_pow]
  field_simp

theorem absorb (a : 0 < σ) (B : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, B*n^k * exp (-(σ*n)) ≤ exp (-(σ/2*n)) := by
  filter_upwards [(decay (half_pos a) B k).eventually_lt_const zero_lt_one] with n t
  rw [show -(σ*n) = -(σ/2*n) + -(σ/2*n) by ring,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le t.le

theorem controls (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, exp |x| ≤ (n:ℝ)^5 ∧ ceiling n x ≤ (n:ℝ)^5 ∧
      (n:ℝ)+‖(x:ℂ)/theta‖+n ≤ (n:ℝ)^5 := by
  have t : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (exp |x|)),
    t.eventually (eventually_ge_atTop (exp |x| ^2+1)),
    t.eventually (eventually_ge_atTop ‖(x:ℂ)/theta‖),
    t.eventually (eventually_ge_atTop 3)] with n a b c d
  have r : 1 ≤ (n:ℝ) := by linarith
  have u : (n:ℝ) ≤ (n:ℝ)^5 := le_self_pow₀ r (by norm_num)
  have v : (n:ℝ) ≤ (n:ℝ)^3 := le_self_pow₀ r (by norm_num)
  refine ⟨a.trans u,?_,?_⟩
  · unfold ceiling
    calc
      _ ≤ (n:ℝ)^3 * (exp |x| ^2+1) := by linarith
      _ ≤ (n:ℝ)^3 * n := mul_le_mul_of_nonneg_left b (by positivity)
      _ = (n:ℝ)^4 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ r (by norm_num)
  refine le_trans (b:=(n:ℝ)^2) ?_ (pow_le_pow_right₀ r (by norm_num))
  nlinarith

theorem scales (x : ℝ) (d : 0 < δ) (s : 0 < σ)
    (l : ∀ n : ℕ, 0 < n → |x| ≤ δ/2*‖theta‖*n → ∀ k : ℕ, small (clock n x)
      (expense n k δ) (B*exp (-(σ*k)))) :
    ∀ᶠ n : ℕ in atTop, small (clock n x) (expense n ⌈δ*n⌉₊ δ)
      (n*exp (-(σ*δ*n))) := by
  have t : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have r := norm_pos_iff.mpr theta_ne
  filter_upwards [eventually_gt_atTop 0,t.eventually (eventually_ge_atTop B),
    (t.const_mul_atTop (by positivity : 0 < δ/2*‖theta‖)).eventually (eventually_ge_atTop |x|)]
    with n p b a
  refine (l n p a _).mono le_rfl (mul_le_mul b ?_ (Real.exp_pos _).le (Nat.cast_nonneg _))
  rw [Real.exp_le_exp,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) s.le

end Clock

end Kummer
end FeedbackProof
end
