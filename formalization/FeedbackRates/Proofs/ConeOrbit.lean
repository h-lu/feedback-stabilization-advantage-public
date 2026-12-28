module

public import FeedbackRates.Proofs.ConeIrrationalLimits

/-!
# An obstruction for evaluations along a continued fraction walk

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

namespace Pairing

def sequence (p : 0 < x) (u : Irrational x) : PairSeq := fun n => (walk p u n).ratios

theorem exclusion (p : 0 < x) (u : Irrational x)
    {d L b c H : ℝ} (pd : 0 < d)
    (box : ∀ᶠ n in atTop, sequence p u n ∈ Icc d L ×ˢ Icc d L)
    (lift : ∀ z : ℝ × ℝ, z ∈ Icc d L ×ˢ Icc d L → ∀ φ : ℕ → ℕ,
      Tendsto φ atTop atTop → Tendsto (sequence p u ∘ φ) atTop (𝓝 z) →
      ∃ s : ℕ → Datum, Track s z.1 z.2 b c ∧ (∀ᶠ n in atTop, (s n).Funded H) ∧
        ∀ n, (s n).slope = (sequence p u (φ n)).1) : False := by
  have e (n : ℕ) : (sequence p u (n+1)).1 = shift (sequence p u n).1 :=
    (walk p u n).forward u
  apply Limits.impossible (b := b) (c := c) (H := H) _ e
  refine ⟨⟨_,isCompact_Icc.prod isCompact_Icc,box⟩,?_⟩
  intro z φ g k
  have m := (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto k (g.eventually box)
  obtain ⟨s,w,f,r⟩ := lift z m φ g k
  refine ⟨s,⟨w,?_,?_,f⟩,r⟩
  · exact irrational_limit (f := fun n => (sequence p u n).1) (tendsto_add_atTop_nat 1)
      (Eventually.of_forall e) pd (box.mono fun _ h => h.1)
      (MapClusterPt.of_comp g k.fst_nhds.mapClusterPt)
  apply irrational_limit (f := fun n => (sequence p u n).2) (tendsto_sub_atTop_nat 1)
    _ pd (box.mono fun _ h => h.2) (MapClusterPt.of_comp g k.snd_nhds.mapClusterPt)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (walk p u n).backward u

end Pairing

end Cone
end FeedbackProof
end
