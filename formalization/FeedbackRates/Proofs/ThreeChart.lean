module

public import FeedbackRates.Proofs.ExplicitChart

/-!
# The complete order-three chart test for real data

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Three

theorem prove_threeChart :
  ∀ A : Family 2 3, positiveTri A →
    (F A < L A → critical A 0 2 ∧ ∃ σ : Equiv.Perm (Fin 2), crossing (exterior (A ∘ σ))) ∧
    (crossing (exterior A) →
      let a := A 0 0 0 / A 0 2 2
      let b := A 1 0 0 / A 1 2 2
      let r := A 0 1 1 / A 0 2 2
      let s := A 1 1 1 / A 1 2 2
      (1 ≤ s * r ^ nu a b → F A = L A) ∧
      (s * r ^ nu a b < 1 →
        (∃ a' b' r' s' c d' u v, inChart (oriented A) a' b' r' s' c d' u v) ∧
        ∀ a' b' r' s' c d' u v, inChart (oriented A) a' b' r' s' c d' u v →
          (F A < L A ↔ chartGain a' b' r' s' c d' u v))) := by
  intro A h
  refine ⟨fun g => ⟨ends h g,ordered h (ends h g)⟩,?_⟩
  intro e
  have o : Ordered A := ⟨h,e⟩
  refine ⟨fun k => (F_le_L A).antisymm (le_of_not_gt (fun g =>
    (not_lt_of_ge k) (o.criterion.mpr (ends h g)))),?_⟩
  intro l
  have z : Ready A := ⟨o,o.criterion.mp l⟩
  exact ⟨⟨_,_,_,_,_,_,_,_,enter z.orient z.free⟩,fun _ _ _ _ _ _ _ _ t => ordered_gain z t⟩

end FeedbackProof
end
