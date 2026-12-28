module

public import FeedbackRates.Proofs.KnotEquality

/-!
# The two endpoint statements reduced to the irrationality of the infinite sum

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Endpoint
open Real (log exp)
open Mech Eff Computable
variable {X : Type} [Primcodable X] {D : X → Prop}

theorem arithmetic_of_irrationality (irr : Irrationality) :
  (∀ a b r s : ℝ, seriesData a b r s → Summable (summand a b r s)) ∧
  (∀ a b r s : ℚ, seriesData a b r s →
    (Irrational (nu a b) → Irrational (star a b r s)) ∧
    (¬ Irrational (nu a b) → ∃ q : ℚ, star a b r s = q) ∧
    (otherEnd a r s = ⊤ ∨ ∃ q : ℚ, otherEnd a r s = ↑(q : ℝ))) := by
  exact ⟨fun _ _ _ _ h => summable h,fun a b r s h =>
    ⟨irr _ _ _ _ h,rational_star a b r s h,rational_other a r s⟩⟩

theorem algorithm_of_irrationality (irr : Irrationality) :
  approximable seriesPromise finiteEnd ∧
  decides seriesPromise (fun x => Irrational (nu (rat x.1) (rat x.2.1))) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 < rat x.2) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 = rat x.2) := by
  exact ⟨approximate,frequency,compare_all irr fst (comp_rat.comp snd) (fun _ h => h)⟩

end Endpoint
end FeedbackProof
end
