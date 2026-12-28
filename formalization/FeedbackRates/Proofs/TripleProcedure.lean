module

public import FeedbackRates.Proofs.SeparatedProcedure
public import FeedbackRates.Proofs.TripleTie

/-!
# Dependency-separated order-three decisions on the given input records

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Three
open Eff Computable
open Real (log)
variable {X : Type} [Primcodable X] {H : X → Prop} {T : X → Family 2 3}

theorem order_strict (irr : Endpoint.Irrationality) (q : decides queryData lessLog) :
    decides orderThree strict :=
  (exact_read.with_ties (H := orderThree) irr q (fun _ h => h.2)).iff
    fun _ h => (Locate.strict_pair h.1).symm

theorem algorithm_of_arithmetic (irr : Endpoint.Irrationality) (rigid : LogTest.Rigidity) :
  decides orderThree equal ∧ decides orderThree strict ∧
    decides threeSeparated equal ∧ decides threeSeparated strict := by
  have d := order_strict irr (LogTest.compare_decision rigid)
  exact ⟨equality_of_strict (fun _ h => h.1) d,d,separated irr⟩

end Three
end FeedbackProof
end
