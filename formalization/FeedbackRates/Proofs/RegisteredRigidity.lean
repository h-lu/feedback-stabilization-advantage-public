module

public import FeedbackRates.Proofs.LineProcedure
import FeedbackRates.Proofs.Registered.Targets

/-!
# Arithmetic decisions from the ordinary four exponentials theorem

The proof of the complex theorem is imported privately. Its adapted sources,
attribution and license texts are in the Registered subdirectory.

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section

namespace FeedbackProof

theorem LogTest.registered_four_exponentials : LogTest.FourExponentials :=
  @SharpShiftTests.ordinary_four_exponentials

theorem prove_logRigidity :
  ∀ x y u v : ℚ, 1 < x → 1 < y → 1 < u → 1 < v →
    Real.log u / Real.log x = Real.log v / Real.log y →
    Irrational (Real.log u / Real.log x) → ∃ q : ℚ, Real.log x / Real.log y = q :=
  LogTest.rigidity_of_four LogTest.registered_four_exponentials

theorem prove_lineAlgorithm :
  decides queryData lessLog ∧
  decides queryData (fun q => Real.log (rat q.2.2.1) / Real.log (rat q.1) =
    Real.log (rat q.2.2.2) / Real.log (rat q.2.1)) ∧
  decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict ∧
  decides lineData blockStrict ∧
  decides lineData (fun x => F (extend (plane x.1) (extras x)) = L (extend (plane x.1) (extras x))) :=
  LogTest.algorithm_of_rigidity prove_logRigidity

end FeedbackProof
