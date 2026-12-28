module

public import FeedbackRates.Cuts.Statement
public import FeedbackRates.Proofs.CostCases
public import FeedbackRates.Proofs.PlaneSearch
public import FeedbackRates.Proofs.ComputedPenalty
public import FeedbackRates.Proofs.BlockReduction

/-!
# Feedback rates · Cuts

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

/-- Proposition 6.4. Computability of the left endpoint on the contracting promise
is equivalent to either semidecision without that promise. The last implication covers
all rational planar pairs, including singular ones. -/
theorem cuts :
  (computesLeft ↔ onDomain REPred blockData blockStrict) ∧
  (computesLeft ↔ onDomain REPred commonData blockStrict) ∧
  ((computesLeft ∨ onDomain REPred blockData blockStrict ∨ onDomain REPred commonData blockStrict) →
    onDomain REPred (pairData 2) planeStrict) := by
  exact FeedbackProof.prove_cuts

/-- §11. For equal costs there is no endpoint test. Scaling restores the original
pair in either order of costs. Singular pairs have equality. -/
theorem equalCosts :
  ∀ A : Family 2 2, (¬ regular A → F A = L A) ∧ (regular A →
    unimod (normal A) ∧ scale (normal A) (costs A) = A ∧
    (F A < L A → F (normal A) < 1) ∧
    (costs A 0 = costs A 1 → (F A < L A ↔ F (normal A) < 1))) := by
  exact FeedbackProof.prove_equalCosts

/-- §11. Unequal ordered costs. Only the normalized feedback promise is made.
Both tests yield upper cuts, without assuming a two-sided algorithm for the endpoint. -/
theorem remainingTest :
  (∀ A : Family 2 2, regular A → costs A 0 < costs A 1 → F (normal A) < 1 →
    let B := normal A
    let c := ![0, costs A 1 - costs A 0]
    H B c = ↑((costs A 1 - costs A 0) * sInf (balanced B)) ∧
    (F A < L A ↔ K B c < H B c)) ∧
  ∀ useH : Bool, onDomain REPred
    (fun x : Input × ℕ => contracted x.1 ∧ costs (plane x.1) 0 < costs (plane x.1) 1 ∧
      0 < rat x.2)
    (fun x =>
      let A := plane x.1
      let c := ![0, costs A 1 - costs A 0]
      (if useH then H (normal A) c else K (normal A) c) < ↑(Real.log (rat x.2))) := by
  exact FeedbackProof.prove_remainingTest

/-- §5.1. Algebraic entries suffice to search for a strict contraction certificate.
Given programs for the costs, the same promise admits decreasing rational upper
approximations to H. No algebraic or real-valued decision oracle is postulated. -/
theorem effectivePenalty :
  let D := fun z => algebraicData z ∧ unimod (algPairOfRows z) ∧ F (algPairOfRows z) < 1
  (∃ f : CostInput →. ℕ × ℕ, Partrec f ∧ ∀ z, D z → ∃ r ∈ f z,
    0 < rat r.1 ∧ rat r.1 < 1 ∧ ∀ x, eucl x = 1 → ∃ w : Word z.length,
      w ≠ [] ∧ w.length ≤ r.2 ∧ eucl ((prod (algPairOfRows z) w).mulVec x) ≤ rat r.1) ∧
  ∃ g : CostInput × ℕ →. ℕ, Partrec g ∧ ∀ z, D z → ∀ c, supplies z c →
    ∃ (a : ℕ → ℕ) (h : ℝ), H (algPairOfRows z) c = ↑h ∧
      (∀ n, a n ∈ g (z,n) ∧ h ≤ rat (a n)) ∧ Antitone (fun n => rat (a n)) ∧
      Tendsto (fun n => (rat (a n) : ℝ)) atTop (𝓝 h) := by
  exact FeedbackProof.prove_effectivePenalty

end Feedback
end
