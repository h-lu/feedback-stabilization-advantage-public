module

public import FeedbackRates.Proofs.PhasesIsometry

/-!
# A summable majorant for the norms of Taylor coefficient vectors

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

namespace Phases
open Estimate (included energy)
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T J L K : ℕ} {H B Y R : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

variable [Fintype κ] {F : ι → κ → ℂ}

theorem energy_nonneg (z : κ → ℂ) : 0 ≤ energy z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_dual (f y : κ → ℂ) :
    ∑ h, (f h * conj (y h)).re ≤ √(energy f * energy y) := by
  refine le_trans (b := ∑ h, ‖f h‖ * ‖y h‖) ?_ <| Real.le_sqrt_of_sq_le
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  exact Finset.sum_le_sum fun h _ => (Complex.re_le_norm _).trans_eq <| by
    rw [norm_mul,Complex.norm_conj]

theorem energy_series {a : ℕ → κ → ℂ} {y : κ → ℂ} {u : ℕ → ℝ}
    (h : ∀ i, HasSum (fun j => a j i) (y i)) (eu : HasSum u B) (nu : ∀ j, 0 ≤ u j)
    (p : ∀ j, energy (a j) ≤ u j ^ 2 * H) (nh : 0 ≤ H) :
    energy y ≤ B ^ 2 * H := by
  have np := energy_nonneg y
  have hg : HasSum (fun j => ∑ i, (a j i * conj (y i)).re) (energy y) := by
    have e : energy y = ∑ i, (y i * conj (y i)).re := by
      simpa only [Complex.ofReal_re,Complex.re_sum] using congrArg Complex.re (square y)
    rw [e]
    exact hasSum_sum (f := fun i j => (a j i * conj (y i)).re)
      fun i _ => Complex.hasSum_re ((h i).mul_right _)
  have q : energy y ≤ B * √(H * energy y) := by
    refine hasSum_le ?_ hg (eu.mul_right _)
    intro j
    refine (energy_dual _ _).trans ?_
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact mul_nonneg (nu _) (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg nh np),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (p _) np
  rcases np.eq_or_lt with e|e
  · rw [← e]
    positivity
  have w := pow_le_pow_left₀ np q 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg nh np),← mul_assoc,pow_two] at w
  exact le_of_mul_le_mul_right w e

end Phases
end Kummer
end FeedbackProof
end
