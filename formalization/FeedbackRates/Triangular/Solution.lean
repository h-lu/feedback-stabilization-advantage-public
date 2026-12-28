module

public import FeedbackRates.Triangular.Statement
public import FeedbackRates.Proofs.LogarithmicCuts
public import FeedbackRates.Proofs.BinarySlots
public import FeedbackRates.Proofs.SixDimensional
public import FeedbackRates.Proofs.CriticalAlgorithms
public import FeedbackRates.Proofs.RegisteredDecision

/-!
# Feedback rates · Triangular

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

/-- §8 opening. Uniform computation of L and semidecision of strict gain for arbitrary
rational invertible triangular families. -/
theorem triangularAlgorithm :
  let D := fun z => valid z ∧ regular (read z) ∧ upper (read z)
  approximable D (fun z => L (read z)) ∧ onDomain REPred D strict := by
  exact FeedbackProof.prove_triangularAlgorithm

/-- Theorem 7.1 and the paragraph following Theorem 7.7. Signs are checked separately
within each mode. There can be arbitrary further coordinates outside the critical block. -/
theorem signAlgorithm :
  onDomain REPred criticalData strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧
      ∃ i, suppliedPair z i a a / suppliedPair z i b b < 0) strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧ b.val = a.val + 2 ∧
      ∀ i j, a ≤ j → j ≤ b → 0 < suppliedPair z i a a * suppliedPair z i j j) strict := by
  exact FeedbackProof.prove_signAlgorithm

/-- Theorem D and Theorem 7.7. Both sides are decidable on all positive triangular
rational triples. The separated subproblem also has its own decision obligation. -/
theorem orderThreeDecision :
  decides orderThree equal ∧ decides orderThree strict ∧
    decides threeSeparated equal ∧ decides threeSeparated strict := by
  exact FeedbackProof.prove_orderThreeDecision

/-- Theorem D, Theorem 8.1. One column of one mode in order six. Clearing a single
common denominator gives the integer version with exactly the same positive diagonals
up to this fixed factor. -/
theorem sixDimensional :
  ∃ (m D : ℕ) (A : Family m 6) (u v : Slot m 6),
    2 ≤ m ∧ 1 < D ∧ rational A ∧ positiveTri A ∧ L A = 1 ∧
    allowedSlots u v ∧ u.2.2 = v.2.2 ∧
    (∀ x y : ℚ, Function.Injective (fill A u v x y) ∧
      positiveTri (fill A u v x y) ∧ L (fill A u v x y) = 1) ∧
    slotComplete A u v false ∧
    let B := fun i => (D : ℝ) • A i
    integral B ∧ positiveTri B ∧ L B = D ∧ slotComplete B u v true ∧
      (∀ x y : ℤ, integral (fill B u v x y) ∧ positiveTri (fill B u v x y) ∧
        L (fill B u v x y) = D) := by
  exact FeedbackProof.prove_sixDimensional

/-- Theorem D, Theorem 8.2. Two integer entries in one row of one rational mode.
The dimension and the two critical indices are fixed, as are both diagonals. -/
theorem twoModes :
  ∃ (d : ℕ) (A : Family 2 d) (u v : Slot 2 d) (a b : Fin d),
    rational A ∧ positiveTri A ∧ L A = 1 ∧ allowedSlots u v ∧ u.2.1 = v.2.1 ∧
    (∀ x y : ℚ, let B := fill A u v x y
                Function.Injective B ∧ positiveTri B ∧ L B = 1 ∧ critical B a b ∧ optimum B (1/2)) ∧
    slotComplete A u v true ∧ slotComplete A u v false := by
  exact FeedbackProof.prove_twoModes

end Feedback
end
