module

public import FeedbackRates.Proofs.ConeEndpoint
public import FeedbackRates.Proofs.EndpointReduction

/-!
# Endpoint arithmetic and exact effective comparison in all rational charts

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

theorem prove_seriesArithmetic :
  (∀ a b r s : ℝ, seriesData a b r s → Summable (summand a b r s)) ∧
  (∀ a b r s : ℚ, seriesData a b r s →
    (Irrational (nu a b) → Irrational (star a b r s)) ∧
    (¬ Irrational (nu a b) → ∃ q : ℚ, star a b r s = q) ∧
    (otherEnd a r s = ⊤ ∨ ∃ q : ℚ, otherEnd a r s = ↑(q : ℝ))) := by
  exact Endpoint.arithmetic_of_irrationality Cone.endpoint

theorem prove_endpointAlgorithm :
  approximable seriesPromise finiteEnd ∧
  decides seriesPromise (fun x => Irrational (nu (rat x.1) (rat x.2.1))) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 < rat x.2) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 = rat x.2) := by
  exact Endpoint.algorithm_of_irrationality Cone.endpoint

end FeedbackProof
end
