module

public import FeedbackRates.Proofs.DecisionEquivalence
public import FeedbackRates.Proofs.RegisteredRigidity

/-!
# Decisions for positive triangular triples

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section

namespace FeedbackProof

theorem prove_orderThreeDecision :
  decides orderThree equal ∧ decides orderThree strict ∧
    decides threeSeparated equal ∧ decides threeSeparated strict :=
  LogTest.decision_equivalence.mp prove_lineAlgorithm

end FeedbackProof
