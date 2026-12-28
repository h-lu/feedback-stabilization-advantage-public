module

public import FeedbackRates.Proofs.PairingLimits
public import FeedbackRates.Proofs.DiscreteIntervals

/-!
# The integer decision and the obstruction to rational many-one completeness

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open OrderedCode

theorem prove_oneParameter :
  ∀ (d : ℕ) (A : Family 2 d) (a b : Fin d), critical A a b →
    ∀ u : Slot 2 d, u.2.1 < u.2.2 →
      (∃ I J : Set ℝ, IsClosed I ∧ IsClosed J ∧ I.OrdConnected ∧ J.OrdConnected ∧
        {t | F (put A u t) = L (put A u t)} = I ∪ J) ∧
      ComputablePred (integerGain A u) ∧
      ¬ hard REPred (fun _ => True) (rationalGain A u) := by
  intro d A a b c u h
  let : NeZero d := ⟨(Nat.zero_lt_of_lt a.isLt).ne'⟩
  obtain ⟨I,J,ci,cj,oi,oj,e⟩ := One.intervals c h
  have gain (t : ℝ) : F (put A u t) < L (put A u t) ↔ t ∉ I ∪ J := by
    rw [← e,Set.mem_ofPred_eq]
    exact ⟨LT.lt.ne,fun k => (F_le_L _).lt_of_ne k⟩
  refine ⟨⟨I,J,ci,cj,oi,oj,e⟩,?_,obstruction oi oj (fun _ => gain _)⟩
  exact (Eff.or (decidable_interval oi) (decidable_interval oj)).not.of_eq
    (fun _ => (gain _).symm)

end FeedbackProof
end
