module

public import FeedbackRates.Proofs.MinorScores

/-!
# Simultaneous comparison of maximum weighted minors in two Galois packets

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

open Matrix
variable {τ : Type} [Fintype τ] {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)]
  {T : (i : τ) → Matrix (I i) (J i) A}

variable [∀ i, Nonempty (I i)] [∀ i, Nonempty (Choice (T i))]

theorem score [H.FiniteIndex] (a : G ⧸ H) (b : ∀ i, affordable (T i) B)
    (w : (i : τ) → J i → ℝ)
    (h : H.index * (Fintype.card τ * (2*B)) < K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i,
      optimum (T i) (w i) + Fintype.card (I i) * (B-K) < measured (T i) (w i) g ∧
      measured (T i) (w i) g ≤ optimum (T i) (w i) + Fintype.card (I i) * B := by
  let c := fun i => (best (Z:=T i) (w i)).choose
  choose v u e p q using fun i => witness (b i) (c i)
  obtain ⟨g,r,z⟩ := weighted a (r:=fun i => Fintype.card (I i)) (fun _ => Fintype.card_pos)
    u e p h
  refine ⟨g,r,fun i => ⟨?_,measured_le (b i) (w i) g⟩⟩
  have j := ((Real.lt_log_iff_exp_lt (log_pos_val g (e i))).mpr (z i)).trans_le (q i g)
  refine lt_of_lt_of_le ?_ ((readout (Z:=T i) (w i) g).choose_spec (c i))
  change weight _ (c i).val + _ < weight _ (c i).val + _
  linarith

def margin (H : Subgroup G) (m : ℕ) (B : ℝ) :=
  H.index * (m * (2*B))

theorem compare_scores [H.FiniteIndex] [L.FiniteIndex] (a : G ⧸ H) (l : G ⧸ L)
    (b : ∀ i, affordable (T i) B) (w : (i : τ) → J i → ℝ)
    (h : margin H (Fintype.card τ) B < K) (p : margin L (Fintype.card τ) B < K) :
    ∃ g f : G, (g : G ⧸ H) = a ∧ (f : G ⧸ L) = l ∧ ∀ i,
    |measured (T i) (w i) g - measured (T i) (w i) f| < Fintype.card (I i) * K := by
  obtain ⟨g,r,z⟩ := score a b w h
  obtain ⟨f,s,y⟩ := score l b w p
  exact ⟨g,f,r,s,fun i => abs_lt.mpr (by
    obtain ⟨u,v⟩ := z i
    obtain ⟨j,k⟩ := y i
    constructor <;> linarith)⟩

end Estimate

end Kummer
end FeedbackProof
end
