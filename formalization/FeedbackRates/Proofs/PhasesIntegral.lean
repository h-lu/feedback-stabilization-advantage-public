module

public import FeedbackRates.Proofs.PhasesChange

/-!
# An equivalent normalization with integer scores and a rational upper bound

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


variable [Fintype κ] {o : κ → ℕ} {U : ℕ}

def score (U k : ℕ) := max ((2*U)^k) k.factorial
def squares (c : ι → ℤ) := ∑ i, (c i).natAbs^2

def admissible (U : ℕ) (c : ι → ℤ) (o : κ → ℕ) : Prop :=
  (∏ h, score U (o h)) ^ 2 ≤
    ((2 * 4^(3*U))^2 * squares c) ^ Fintype.card κ * (∏ h, (2*U)^(o h)) ^ 2

theorem cast_score (p : 0 < U) (k : ℕ) :
    (score U k:ℝ) = gain U k * (2 * U:ℝ)^k := by
  simp only [score,Nat.cast_max,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,gain]
  rw [max_mul_of_nonneg _ _ (by positivity),one_mul,div_mul_cancel₀ _ (by positivity)]

theorem cast_squares (c : ι → ℤ) : (squares c:ℝ) = mass c := by
  rw [squares,Nat.cast_sum,mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs]

theorem to_integers (p : 0 < U) (q : (∏ h, gain U (o h))^2 ≤
    ((2 * exp (3*U))^2 * mass c) ^ Fintype.card κ) : admissible U c o := by
  unfold admissible
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_ofNat,cast_score p,
    cast_squares,Finset.prod_mul_distrib]
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right (q.trans ?_) (sq_nonneg _)
  have e := (two_bounds (3*U)).1
  push_cast at e
  have hm := mass_nonneg c
  gcongr

end Phases
end Kummer
end FeedbackProof
end
