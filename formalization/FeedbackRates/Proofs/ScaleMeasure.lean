module

public import FeedbackRates.Proofs.PolynomialMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Additive heights and their relation to bounded coefficients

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

def height (p : ℤ[X]) := log (overC p).mahlerMeasure

theorem measure (e : p ≠ 0) : 1 ≤ (overC p).mahlerMeasure := by
  simpa only [overC,algebraMap_int_eq] using one_le_mahlerMeasure_of_ne_zero e

theorem measure_exp (e : p ≠ 0) : (overC p).mahlerMeasure = exp (height p) :=
  (Real.exp_log (zero_lt_one.trans_le (measure e))).symm

theorem height_nonneg (e : p ≠ 0) : 0 ≤ height p := Real.log_nonneg (measure e)

theorem height_mul (e : p ≠ 0) (f : q ≠ 0) : height (p*q) = height p + height q := by
  rw [height,overC,Polynomial.map_mul,mahlerMeasure_mul,Real.log_mul]
  · rfl
  · exact (zero_lt_one.trans_le (measure e)).ne'
  · exact (zero_lt_one.trans_le (measure f)).ne'

theorem degree_over (p : ℤ[X]) : (overC p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective cinj p

theorem measure_bound (p : ℤ[X]) (b : bounded p H) :
    (overC p).mahlerMeasure ≤ (p.natDegree+1:ℝ)*H := by
  apply (mahlerMeasure_le_sum_norm_coeff _).trans
  rw [sum_over_range _ (fun n => norm_zero),degree_over]
  apply le_trans (Finset.sum_le_card_nsmul _ _ H ?_)
  · simp
  intro n _
  rw [overC,coeff_map,algebraMap_int_eq,eq_intCast,Complex.norm_intCast]
  exact b n

theorem height_bound (e : p ≠ 0) (b : bounded p (exp H)) :
    height p ≤ p.natDegree + H := by
  rw [← Real.exp_le_exp,← measure_exp e,Real.exp_add]
  exact (measure_bound p b).trans
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))

end Spectrum
end LogMatrix
end FeedbackProof
end
