module

public import FeedbackRates.Proofs.NegativeProcedure
public import FeedbackRates.Proofs.IntervalProcedure

/-!
# Combining the semi-algorithm, the negative case, and the three-coordinate case

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Locate
open Eff Computable
open Real (log)
variable {X : Type} [Primcodable X] {H : X → Prop} {z : Input} {a b j : ℕ}

theorem algorithm_of_irrationality (irr : Endpoint.Irrationality) :
  onDomain REPred criticalData strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧
      ∃ i, suppliedPair z i a a / suppliedPair z i b b < 0) strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧ b.val = a.val + 2 ∧
      ∀ i j, a ≤ j → j ≤ b → 0 < suppliedPair z i a a * suppliedPair z i j j) strict := by
  exact ⟨strict_search,Vanish.negative_test,positive_test irr⟩

end Locate
end FeedbackProof
end
