module

public import FeedbackRates.Proofs.WeylTransport

/-!
# Uniform holomorphic interpolation of a nonintegral cyclic character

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

def wave (v : ℂ) := Complex.exp ∘ ((fun _ : ℂ => v/theta) * id)

def quotient (v : ℂ) := regular * dslope (wave v) 0

theorem wave_apply (u v : ℂ) : wave v u = Complex.exp (v/theta * u) := rfl

theorem slope_apply (a : u ≠ 0) (v : ℂ) :
    dslope (wave v) 0 u = (Complex.exp (v/theta*u)-1)/u := by
  rw [dslope_of_ne _ a,slope_def_field,wave_apply,wave_apply,mul_zero,Complex.exp_zero,sub_zero]

theorem quotient_apply (a : u ≠ 0) (v : ℂ) :
    quotient v u = (Complex.exp (v/theta*u)-1)/(Complex.exp u-1) := by
  rw [quotient,Pi.mul_apply,regular_of_ne a,slope_apply a]
  rw [div_mul_div_comm,mul_comm u,mul_div_mul_right _ _ a]

theorem quotient_holo (v : ℂ) :
    DifferentiableOn ℂ (quotient v) (Metric.ball 0 ‖theta‖) := by
  apply regular_holo.mul
  intro z _
  have e : AnalyticAt ℂ (wave v) z := (analyticAt_const.mul analyticAt_id).cexp
  exact (e.dslope 0).differentiableAt.differentiableWithinAt

theorem circle (b : 0 < R) (c : R < ‖theta‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℂ, ∀ z ∈ Metric.sphere (0:ℂ) R, ‖quotient v z‖ ≤ B*exp ‖v‖ := by
  obtain ⟨C,h⟩ := (isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn
    (regular_holo.continuousOn.mono (Metric.sphere_subset_ball c))
  refine ⟨|C| *2/R,by positivity,fun v z hz => ?_⟩
  have a : ‖z‖ = R := by rwa [Metric.mem_sphere,dist_zero_right] at hz
  have n := norm_pos_iff.mp (a.symm ▸ b : 0 < ‖z‖)
  have f : ‖v/theta*z‖ ≤ ‖v‖ := by
    rw [norm_mul,norm_div,a,div_mul_eq_mul_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr theta_ne)).mpr
      (mul_le_mul_of_nonneg_left c.le (norm_nonneg _))
  have u : ‖Complex.exp (v/theta*z)-1‖ ≤ 2 * exp ‖v‖ :=
    (norm_sub_le _ _).trans (by
      rw [norm_one,two_mul]
      exact add_le_add ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr f))
        (Real.one_le_exp_iff.mpr (norm_nonneg _)))
  rw [quotient,Pi.mul_apply,norm_mul,slope_apply n,norm_div,a,
    show |C| *2/R*exp ‖v‖ = |C| *((2*exp ‖v‖)/R) by ring]
  exact mul_le_mul ((h z hz).trans (le_abs_self _)) (div_le_div_of_nonneg_right u b.le)
    (by positivity) (abs_nonneg _)

end Weyl

end Clock

end Kummer
end FeedbackProof
end
