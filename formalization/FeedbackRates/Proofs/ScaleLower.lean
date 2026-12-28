module

public import FeedbackRates.Proofs.ScaleCoprime

/-!
# A uniform lower bound for one of two relatively prime evaluations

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

def price (p q : ℤ[X]) :=
  (p.natDegree:ℝ) * q.natDegree + q.natDegree * height p + p.natDegree * height q

theorem price.symm (p q : ℤ[X]) : price p q = price q p := by
  unfold price
  ring

theorem price.majorant (e : p ≠ 0) (f : q ≠ 0) :
    2 ^ (p.natDegree*q.natDegree)*(overC p).mahlerMeasure^q.natDegree*
      (overC q).mahlerMeasure^p.natDegree ≤ exp (price p q) := by
  have b : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [measure_exp e,measure_exp f,← Real.exp_nat_mul,← Real.exp_nat_mul,price,Real.exp_add,
    Real.exp_add]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  have y := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) b (p.natDegree*q.natDegree)
  rw [← Real.exp_nat_mul,Nat.cast_mul,mul_one] at y
  exact y

theorem one_side (e : p ≠ 0) (f : q ≠ 0) (r : p.resultant q ≠ 0)
    (l : w ∈ (overC p).roots) (s : ∀ u ∈ (overC q).roots, ‖(x:ℂ)-w‖ ≤ ‖(x:ℂ)-u‖) :
    exp (-price p q) ≤ |aeval x q| := by
  have y := (resultant_norm r).trans (resultant_estimate (measure f) l s)
  rw [degree_over,degree_over] at y
  rw [real_as_complex,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact y.trans (mul_le_mul_of_nonneg_right (price.majorant e f) (norm_nonneg _))

theorem dichotomy (e : p ≠ 0) (f : q ≠ 0) (b : p.natDegree ≠ 0)
    (r : p.resultant q ≠ 0) (x : ℝ) :
    exp (-price p q) ≤ |aeval x q| ∨ exp (-price q p) ≤ |aeval x p| := by
  rcases closest (P:=overC p) (by rwa [degree_over]) (x:ℂ) (overC q) with
    ⟨z,l,s⟩|⟨z,l,s⟩
  · exact Or.inl (one_side e f r l s)
  apply Or.inr
  apply one_side f e _ l s
  rw [resultant_comm] at r
  exact right_ne_zero_of_mul r

end Spectrum
end LogMatrix
end FeedbackProof
end
