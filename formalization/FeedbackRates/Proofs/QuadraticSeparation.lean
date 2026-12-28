module

public import FeedbackRates.Proofs.QuadraticBand

/-!
# A quantitative obstruction to simultaneous comparison on finite bands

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

variable {R : Type} [CommRing R]

namespace Shape
variable (q : Shape ι) [DecidableEq ι]

variable [Fintype ι]

theorem discrepancy_point {L : ℕ} {δ : ℝ} (s : Size (Copies ι κ)) (z : Slot ι → Size (Copies ι κ))
    (B : ℝ) (u : ∀ j, q.target (z j) n L ≤ B)
    (g : (Fintype.card ι + 2 : ℝ) * (B + L * δ) + ∑ k ∈ Finset.range L, error s D (n^(k+1)) <
      source s n L) :
    ∃ j, ∃ k < L, q.piece (z j) n k 0 + δ < q.piece s n k (q.atSample D j) := by
  by_contra! r
  have v : q.discrepancy s n L D z ≤ (Fintype.card ι + 2 : ℝ) * (L * δ) := by
    rw [discrepancy]
    have c : (Fintype.card (Slot ι):ℝ) = Fintype.card ι + 2 := by simp [Slot]; ring
    rw [← c,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j _
    rw [← nsmul_eq_mul,← Finset.card_range L,← Finset.sum_const,Finset.card_range]
    apply Finset.sum_le_sum
    intro k hk
    exact sub_le_iff_le_add'.mpr (r j k (Finset.mem_range.mp hk))
  rw [mul_add] at g
  exact g.not_ge ((q.upper s n L D z B u).trans (add_le_add_left (add_le_add_right v _) _))

variable {q} {H : Subgroup G}

theorem Packet.separation (P : q.Packet H D N t) (b : 0 < N) (w : n ∣ N)
    (d : marked n t r) {L : ℕ} {δ : ℝ}
    (s : Size (Copies ι κ)) (z : Slot ι → Size (Copies ι κ))
    (B : ℝ) (u : ∀ j, q.target (z j) n L ≤ B)
    (v : (Fintype.card ι + 2 : ℝ) * (B + L * δ) + ∑ k ∈ Finset.range L, error s D (n^(k+1)) <
      source s n L) :
    ∃ j, ∃ k < L, ∀ g : G, (g : G ⧸ lock H N P.r) = P.coset j →
      g ∈ H ∧ (∃ h, sends n r h g) ∧ ∀ h, sends n r h g →
      q.piece (z j) n k 0 + δ < q.piece s n k (fun i => (h i : ℤ)) := by
  obtain ⟨j,k,f,l⟩ := q.discrepancy_point s z B u v
  refine ⟨j,k,f,fun g e => ⟨(P.maps j g e).1,⟨_,P.at_level b w d j e⟩,fun h a => ?_⟩⟩
  rwa [P.piece_eq b w d s k j e a]

variable (q)

/-- Congruences in a marking of depth N are required only at divisors n of N. -/
def Separated (H : Subgroup G) (D N : ℕ) (t : ι → ℝ) : Prop :=
  ∃ P : q.Packet H D N t, ∀ n, n ∣ N → ∀ r, marked n t r →
  ∀ L : ℕ, ∀ δ B : ℝ, ∀ s : Size (Copies ι (Fin 2)), ∀ z : Slot ι → Size (Copies ι (Fin 2)),
  (∀ j, q.target (z j) n L ≤ B) →
  (Fintype.card ι + 2 : ℝ) * (B + L * δ) + ∑ k ∈ Finset.range L, error s D (n^(k+1)) <
    source s n L →
  ∃ j, ∃ k < L, ∀ g : G, (g : G ⧸ lock H N P.r) = P.coset j →
    g ∈ H ∧ (∃ h, sends n r h g) ∧ ∀ h, sends n r h g →
    q.piece (z j) n k 0 + δ < q.piece s n k (fun i => (h i : ℤ))

theorem separates (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → q.Separated H D N t := by
  obtain ⟨D,p,l⟩ := q.packets a k H
  refine ⟨D,p,fun N b => ?_⟩
  obtain ⟨P⟩ := l N b
  exact ⟨P,fun n w _ d _ _ B s z => P.separation b w d s z B⟩

def Obstruction : Prop :=
  ∃ t : ι → ℝ, (∀ i, rationalExp (t i)) ∧ (∀ i, 0 < t i) ∧ LinearIndependent ℚ t ∧
    q.line t ≠ 0 ∧ q.line t none = 0 ∧ ∀ H : Subgroup G, H.FiniteIndex →
      ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → q.Separated H D N t

theorem obstruction_iff : q.Obstruction ↔ ¬q.FixedValue := by
  constructor
  · rintro ⟨t,a,p,k,_,e,_⟩ h
    exact h t a p k e
  intro h
  unfold FixedValue at h
  push Not at h
  obtain ⟨t,a,p,k,e⟩ := h
  exact ⟨t,a,p,k,q.line_nonzero t,e,fun H _ => q.separates a k H⟩

end Shape

theorem obstruction : ¬LogTest.Rigidity ↔ chain.Obstruction ∨ grid.Obstruction := by
  rw [rigidity_shapes,Shape.obstruction_iff,Shape.obstruction_iff]
  tauto

end Kummer
end FeedbackProof
end
