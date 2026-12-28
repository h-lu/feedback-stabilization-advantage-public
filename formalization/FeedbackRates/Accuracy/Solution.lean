module

public import Statement
public import FeedbackRates.Proofs.Integral
public import FeedbackRates.Proofs.IdleCode
public import FeedbackRates.Proofs.OptimalEstimate
public import FeedbackRates.Proofs.TwoRates

/-!
# Feedback rates · Accuracy

Haibo Lu, *When does state feedback improve the rate of a linear switched system?*
Proofs for the frozen R3 statements.
Generated from Statement.lean. Original Lean source licensed under Apache-2.0.
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace Feedback
variable {m d k : ℕ}

/-- (10.1). A computable halting reduction with two integer letters and a single
varying entry of letter zero, including the survival assertion for every prefix. -/
theorem idleCode :
  ∃ (k : ℕ) (Q : Family 2 (3 * (k - 1))) (u : Slot 2 (3 * (k - 1))) (v : ℕ → ℕ),
    3 ≤ k ∧ integral Q ∧ u.1 = 0 ∧ Computable v ∧
    ∃ x : Vec (3 * (k - 1)), (∀ j, ∃ n : ℤ, x j = n) ∧
    ∀ e, let B := put Q u (integer (v e))
         B 0 ^ 2 = B 0 ∧ B 1 ^ (k-1) = 1 ∧
         (halt e ↔ ∃ w : Word 2, w ≠ [] ∧ prod B w = 0) ∧
         (¬ halt e → ∀ w, (prod B w).mulVec x ≠ 0) := by
  exact FeedbackProof.prove_idleCode

/-- Theorem 10.1 and Table 1. The dimension threshold precedes both m and c. -/
theorem fixedL :
  ∃ D : ℕ, 0 < D ∧ ∀ (d m : ℕ), D ≤ d → 2 ≤ m →
    complete REPred REPred (fun z => shape m d z ∧ L (read z) = 1) strict ∧
    ∀ c : ℚ, admissible m c → fixedHardness m d c := by
  exact FeedbackProof.prove_fixedL

/-- Theorem B, optimal absolute error. The least error is attained by the midpoint
itself. No requirement that an estimator be correct or halt outside its promise. -/
theorem optimalError :
  ∃ D : ℕ, 0 < D ∧ ∀ (d m : ℕ), D ≤ d → 2 ≤ m →
    let E := ((m : ℝ) - 1) / 2
    IsLeast {e | ∃ g, achieves m d g e} E ∧
      ∃ q : ℕ, rat q = ((m : ℚ) + 1) / 2 ∧ achieves m d (fun _ => Part.some q) E := by
  exact FeedbackProof.prove_optimalError

/-- §10.1. The variable integer occurs in rational matrices. Fully integral families
with L = 1 have no strict improvement. -/
theorem integralBoundary :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d, integral A →
    (F A < 1 ↔ ∃ w : Word m, w ≠ [] ∧ prod A w = 0) ∧ (L A = 1 → F A = 1) := by
  exact FeedbackProof.prove_integralBoundary

/-- Corollary 10.3 and Table 1. The specified rate matters even at two possible levels. -/
theorem twoRatePromises :
  ∀ m : ℕ, 2 ≤ m → ∀ c : ℚ, admissible m c →
    twoClasses (twoValues m c) c ∧
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, twoClasses (fun z => twoValues m c z ∧ z.2.1 = d) c := by
  exact FeedbackProof.prove_twoRatePromises

end Feedback
end
