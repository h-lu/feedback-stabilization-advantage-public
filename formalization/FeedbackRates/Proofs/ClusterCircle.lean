module

public import FeedbackRates.Proofs.ClusterWindow

/-!
# Upper bounds from the maximum on a disk

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

theorem unit_limit (g : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ 1) : P.mahlerMeasure ≤ 1 := by
  by_cases e : P = 0
  · simp [e]
  rw [mahlerMeasure_def_of_ne_zero e,Real.exp_le_one_iff]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg (by positivity)
  intro w _
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (g _ (by simp [norm_circleMap_zero])))

theorem unit_upper (g : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ exp B) :
    P.mahlerMeasure ≤ exp B := by
  have a : (C (exp (-B) : ℂ) * P).mahlerMeasure ≤ 1 := by
    apply unit_limit
    intro w u
    rw [eval_mul,eval_C,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact g w u
  rw [mahlerMeasure_mul,mahlerMeasure_const,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at a
  exact a

theorem disk_upper (g : ∀ w : ℂ, ‖w-z‖ ≤ exp (-K) → ‖P.eval w‖ ≤ exp B) :
    (P.comp (disk K z)).mahlerMeasure ≤ exp B := by
  apply unit_upper
  intro w h
  rw [eval_comp]
  apply g
  rw [disk,eval_add,eval_mul,eval_C,eval_X,eval_C,add_sub_cancel_right,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h

theorem at_one (e : p ≠ 0) (g : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(overC p).eval w‖ ≤ exp B) :
    height p ≤ B := by
  rw [← Real.exp_le_exp,← measure_exp e]
  exact unit_upper g

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
