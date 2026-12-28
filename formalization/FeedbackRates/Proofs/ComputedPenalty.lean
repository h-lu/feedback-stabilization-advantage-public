module

public import FeedbackRates.Proofs.AlgebraicInputs

/-!
# Contracting covers and decreasing names for the constrained infimum

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Cut Eff Computable

theorem prove_effectivePenalty :
  let D := fun z => algebraicData z ∧ unimod (algPairOfRows z) ∧ F (algPairOfRows z) < 1
  (∃ f : CostInput →. ℕ × ℕ, Partrec f ∧ ∀ z, D z → ∃ r ∈ f z,
    0 < rat r.1 ∧ rat r.1 < 1 ∧ ∀ x, eucl x = 1 → ∃ w : Word z.length,
      w ≠ [] ∧ w.length ≤ r.2 ∧ eucl ((prod (algPairOfRows z) w).mulVec x) ≤ rat r.1) ∧
  ∃ g : CostInput × ℕ →. ℕ, Partrec g ∧ ∀ z, D z → ∀ c, supplies z c →
    ∃ (a : ℕ → ℕ) (h : ℝ), H (algPairOfRows z) c = ↑h ∧
      (∀ n, a n ∈ g (z,n) ∧ h ≤ rat (a n)) ∧ Antitone (fun n => rat (a n)) ∧
      Tendsto (fun n => (rat (a n) : ℝ)) atTop (𝓝 h) := by
  intro D
  constructor
  · obtain ⟨f,b,h⟩ := find_good (D := algD) (len Computable.id)
      (rows_ok.comp Computable.id (fun _ s => s.1)) (fun _ s => s.1.1)
      (fun _ s => by rw [letters_rows]; exact s.2.2)
    refine ⟨f,b,fun z hz => ?_⟩
    obtain ⟨r,a,u⟩ := h z hz
    exact ⟨r,a,u.1,u.2.1,by simpa only [id_eq,letters_rows] using good_cover u⟩
  obtain ⟨g,b,h⟩ := alg_upper.names
  refine ⟨g,b,fun z hz c s => ?_⟩
  obtain ⟨a,m⟩ := h z ⟨hz,c,s⟩
  have e := value_eq hz
  rw [price_eq s] at e
  exact ⟨a,algValue z,e,m⟩

end FeedbackProof
end
