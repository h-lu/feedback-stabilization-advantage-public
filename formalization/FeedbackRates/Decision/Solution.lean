module

public import FeedbackRates.Decision.Statement
public import FeedbackRates.Proofs.Programs
public import FeedbackRates.Proofs.Records
public import FeedbackRates.Proofs.RadiusTest
public import FeedbackRates.Proofs.UpperNames
public import FeedbackRates.Proofs.IntegerHierarchy

/-!
# Feedback rates · Decision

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

/-- §3. Exact input records cover every advertised family. Validity and integrality
of valid records are decidable. Division uses the represented positive denominator. -/
theorem representation :
  (∀ a : ℤ, ∃ n, integer n = a) ∧ (∀ q : ℚ, ∃ n, rat n = q) ∧
    ComputablePred valid ∧ ComputablePred (fun z => valid z ∧ integral (read z)) ∧
    (∀ z, valid z → rational (read z) ∧ presents (read z) z) ∧
    (∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
      Function.Injective A → rational A → ∃ z, presents A z) ∧
    (∀ (m d : ℕ) (A : Family m d) (z : Input), presents A z →
      F (read z) = F A ∧ L (read z) = L A) := by
  exact FeedbackProof.prove_representation

/-- §3. The sources of the unbounded-history and single-event reductions. -/
theorem programClasses :
  complete REPred REPred (fun _ => True) halt ∧ ¬ ComputablePred halt ∧
    ¬ REPred (fun e => ¬ halt e) ∧ complete piTwo piTwo (fun _ => True) total := by
  exact FeedbackProof.prove_programClasses

/-- Theorem A. General exact rational input and the rational F = 1 promise. -/
theorem rationalHierarchy :
  classifications valid ∧ classifications (fun z => valid z ∧ F (read z) = 1) ∧
    piTwo (fun z => valid z ∧ equal z) ∧ sigmaTwo (fun z => valid z ∧ strict z) := by
  exact FeedbackProof.prove_rationalHierarchy

/-- Theorem A. Fixed order five and fixed alphabet, or two modes of fixed order.
Section 11 also gives every larger fixed alphabet. -/
theorem integerHierarchy :
  (∃ m : ℕ, 3 ≤ m ∧ oneSlotHierarchy m 5) ∧
  (∃ d : ℕ, 0 < d ∧ oneSlotHierarchy 2 d) ∧
  (∀ m : ℕ, 2 ≤ m → ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D,
    oneSlotHierarchy m d ∧ classifications (shape m d) ∧
    classifications (fun z => shape m d z ∧ F (read z) = 1)) := by
  exact FeedbackProof.prove_integerHierarchy

/-- §3, (3.1). The bounded search predicate is decidable. The threshold is strictly positive. -/
theorem certificates :
  (∀ d : ℕ, 0 < d → IsNorm (supNorm (d := d))) ∧
  ComputablePred (fun x : Input × ℕ × ℕ =>
    valid x.1 ∧ 0 < rat x.2.1 ∧ covers (read x.1) supNorm (rat x.2.1) x.2.2) ∧
  (∀ z, valid z → (equal z ↔ ∀ r : ℚ, 0 < r → ∀ n ≥ 1, covers (read z) supNorm r n →
    ∃ w, w ≠ [] ∧ op supNorm (prod (read z) w) < (r : ℝ) ^ w.length)) ∧
  upperNames (fun z => F (read z)) ∧ upperNames (fun z => L (read z)) := by
  exact FeedbackProof.prove_certificates

/-- §3. Two uniform strict upper tests and a semidecision given a name for L. -/
theorem rateSearches :
  (∀ feedback : Bool, REPred (fun x : Input × ℕ =>
    valid x.1 ∧ radius feedback (read x.1) < (rat x.2 : ℝ))) ∧
  onDomain REPred (fun x : Input × ℕ => valid x.1 ∧ namesL x.1 x.2)
    (fun x => strict x.1) := by
  exact FeedbackProof.prove_rateSearches

/-- §3.3. A fixed positive rational separation makes equality semidecidable at F = 1. -/
theorem separatedEquality :
  onDomain REPred (fun x : Input × ℕ => valid x.1 ∧ 0 < rat x.2 ∧ F (read x.1) = 1 ∧
    (L (read x.1) = 1 ∨ 1 + (rat x.2 : ℝ) ≤ L (read x.1))) (fun x => equal x.1) := by
  exact FeedbackProof.prove_separatedEquality

end Feedback
end
