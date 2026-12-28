module

public import FeedbackRates.Proofs.PhasesSeries

/-!
# Taylor weights adapted to individual orders of vanishing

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


def gain (B : ℝ) (k : ℕ) := max 1 (k.factorial / (2 * B) ^ k)

def budget (B : ℝ) (j : ℕ) := exp (2 * B) * (1/2) ^ j

theorem sum_budget (B : ℝ) : HasSum (budget B) (2 * exp (2 * B)) := by
  rw [mul_comm]
  exact hasSum_geometric_two.mul_left _

theorem single (p : 0 < B) (h : k ≤ n) :
    (k.factorial:ℝ) / B^k * (B^n / n.factorial) ≤ exp B := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ p.le j)
  rw [div_mul_div_comm,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
  have hle : (k.factorial:ℝ) * j.factorial ≤ (k+j).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  convert mul_le_mul_of_nonneg_left hle (show 0 ≤ B^k * B^j by positivity) using 1 <;> ring

theorem gain_bound (p : 0 < B) (h : k ≤ n) :
    gain B k * (B ^ n / n.factorial) ≤ budget B n := by
  have hp : 0 < 2*B := by positivity
  suffices gain B k * ((2*B)^n / n.factorial) ≤ exp (2*B) by
    convert mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ (1/2)^n by positivity) using 1
    rw [mul_pow,div_pow,one_pow]
    field_simp
    rfl
  unfold gain
  rw [max_mul_of_nonneg _ _ (by positivity)]
  refine max_le ?_ (single hp h)
  simpa using single hp (Nat.zero_le n)

end Phases
end Kummer
end FeedbackProof
end
