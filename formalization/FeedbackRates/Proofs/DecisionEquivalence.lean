module

public import FeedbackRates.Proofs.CoincidenceProblem
public import FeedbackRates.Proofs.TripleProcedure
public import FeedbackRates.Proofs.TripleEncoding
public import FeedbackRates.Proofs.ConeEndpoint

/-!
# Logarithm equality, scalar extensions, and full positive triangular triples

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable


theorem order_strict_iff :
    decides orderThree strict ↔ decides queryData lessLog :=
  ⟨LogGate.reverse_decision,Three.order_strict Cone.endpoint⟩

theorem order_equal_iff :
    decides orderThree equal ↔ decides orderThree strict := by
  refine ⟨fun h => h.not.iff ?_,Three.equality_of_strict (fun _ h => h.1)⟩
  intro z h
  rw [Locate.equal_pair h.1,Locate.strict_pair h.1]
  exact ⟨fun n => lt_of_le_of_ne (F_le_L _) n,LT.lt.ne⟩

theorem triple_criterion :
    Semi queryData exceptionAt ↔
  decides orderThree equal ∧ decides orderThree strict ∧
    decides threeSeparated equal ∧ decides threeSeparated strict := by
  rw [residual_iff,coincidence_iff,← order_strict_iff]
  exact ⟨fun h => ⟨order_equal_iff.mpr h,h,Three.separated Cone.endpoint⟩,fun h => h.2.1⟩

/-- The two original uniform decision statements have exactly the same strength. -/
theorem decision_equivalence :
  (decides queryData lessLog ∧
  decides queryData (fun q => Real.log (rat q.2.2.1) / Real.log (rat q.1) =
    Real.log (rat q.2.2.2) / Real.log (rat q.2.1)) ∧
  decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict ∧
  decides lineData blockStrict ∧
  decides lineData (fun x => F (extend (plane x.1) (extras x)) = L (extend (plane x.1) (extras x)))) ↔
  (decides orderThree equal ∧ decides orderThree strict ∧
    decides threeSeparated equal ∧ decides threeSeparated strict) :=
  line_criterion.symm.trans triple_criterion

end LogTest
end FeedbackProof
end
