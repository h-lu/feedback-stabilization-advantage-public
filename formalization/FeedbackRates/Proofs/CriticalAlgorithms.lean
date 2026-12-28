module

public import FeedbackRates.Proofs.ConeEndpoint
public import FeedbackRates.Proofs.SignProcedure
public import FeedbackRates.Proofs.SeparatedProcedure

/-!
# Sign tests and the separated case of the three-coordinate decision problem

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

theorem prove_signAlgorithm :
  onDomain REPred criticalData strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧
      ∃ i, suppliedPair z i a a / suppliedPair z i b b < 0) strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧ b.val = a.val + 2 ∧
      ∀ i j, a ≤ j → j ≤ b → 0 < suppliedPair z i a a * suppliedPair z i j j) strict := by
  exact Locate.algorithm_of_irrationality Cone.endpoint

/-- The second pair of decisions in Theorem 7.7, without any logarithmic rigidity input. -/
theorem separated_decisions : decides threeSeparated equal ∧ decides threeSeparated strict :=
  Three.separated Cone.endpoint

end FeedbackProof
end
