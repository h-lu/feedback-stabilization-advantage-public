module

public import FeedbackRates.Proofs.WeylWindow

/-!
# Separation of unequal central scalars on the inverse linear scale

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

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

theorem at_zero (u : ℂ) :
    Tendsto (fun n : ℕ => u/n) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1
  have f := (Complex.continuous_ofReal.tendsto _).comp h
  simpa [Function.comp_def,div_eq_mul_inv] using f.const_mul u

theorem linearization (u : ℂ) :
    Tendsto (fun n : ℕ => (n:ℂ)*(mark n u-1)) atTop (𝓝 u) := by
  by_cases w : u = 0
  · simp [w,mark]
  have b := (analyticAt_cexp (z:=0)).dslope 0
  have c := (b.continuousAt.tendsto.comp (at_zero u)).const_mul u
  rw [dslope_same,Complex.deriv_exp,Complex.exp_zero,mul_one] at c
  apply c.congr'
  filter_upwards [eventually_gt_atTop 0] with n p
  have k : (n:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  simp only [Function.comp_apply,dslope_of_ne _ (div_ne_zero w k),slope_def_field,sub_zero,
    Complex.exp_zero,mark]
  field_simp

theorem linear_difference (u v : ℂ) :
    Tendsto (fun n : ℕ => (n:ℝ)*‖mark n u-mark n v‖) atTop (𝓝 ‖u-v‖) := by
  have h := ((linearization u).sub (linearization v)).norm
  exact h.congr fun n => by rw [← mul_sub,sub_sub_sub_cancel_right,norm_mul,Complex.norm_natCast]

theorem discern (p : 0 < σ) (e : 0 < ρ) (a : u ≠ v) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*(exp (-(σ*n))+exp (-(ρ*n))) < ‖mark n u-mark n v‖ := by
  have b := (linear_difference u v).eventually_const_lt
    (half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr a)))
  have h := ((decay p 1 2).add (decay e 1 2))
  rw [zero_add] at h
  filter_upwards [b,h.eventually_lt_const
    (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr a))),eventually_gt_atTop 0] with n t r m
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) n)
  exact lt_trans (lt_of_eq_of_lt (by ring) r) t

theorem central_choice (p : 0 < σ) (e : 0 < ρ) (a : u ≠ v) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Z : Matrix (Fin n) (Fin n) ℂ,
      small (Z - scalarMatrix n (mark n u - mark n v)) (allowance n m) (exp (-(σ*n))) →
      ∀ k : ℕ, small Z k (exp (-(ρ*n))) → n ≤ k + allowance n m := by
  filter_upwards [discern e p a] with n l Z h k b
  exact split_lower (Real.exp_pos _).le (Real.exp_pos _).le h b (fun _ => l)

end Weyl

end Clock

end Kummer
end FeedbackProof
end
