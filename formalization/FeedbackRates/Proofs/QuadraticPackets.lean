module

public import FeedbackRates.Proofs.KummerMass
public import FeedbackRates.Proofs.QuadraticFibers

/-!
# Arithmetic transport of all the quadratic test rows on every subband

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

def row (D : ℕ) (j : Slot ι) (i : ι) := D * q.sample j i

variable [Fintype ι]

structure Packet (H : Subgroup G) (D N : ℕ) (t : ι → ℝ) where
  r : ι → A
  mark : marked N t r
  finite : (lock H N r).FiniteIndex
  bound : (lock H N r).index ≤ H.index*N^(Fintype.card ι+1)
  coset : Slot ι → G ⧸ lock H N r
  maps : ∀ j : Slot ι, ∀ g : G, (g : G ⧸ lock H N r) = coset j → g ∈ H ∧ sends N r (q.row D j) g

theorem packets (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 0 < N → Nonempty (q.Packet H D N t) := by
  obtain ⟨D,p,f⟩ := stable a k H
  refine ⟨D,p,fun N b => ?_⟩
  let : NeZero N := ⟨b.ne'⟩
  obtain ⟨r,d⟩ := marking b a
  choose g u using fun j => packet (f b d (q.sample j))
  obtain ⟨l,z⟩ := lock_index H d
  exact ⟨⟨r,d,l,z,g,u⟩⟩

variable {q} {H : Subgroup G}

theorem Packet.lift_bound (P : q.Packet H D N t) {L : Subgroup G} (l : L ≤ lock H N P.r)
    (j : Slot ι) : L.index ≤ Nat.card (lifts l (P.coset j)) * (H.index*N^(Fintype.card ι+1)) :=
  (lift_index l _).symm.le.trans (Nat.mul_le_mul_left _ P.bound)

theorem Packet.at_level (P : q.Packet H D N t) (b : 0 < N) (w : n ∣ N)
    (d : marked n t r) (j : Slot ι) {g : G} (e : (g : G ⧸ lock H N P.r) = P.coset j) :
    sends n r (q.row D j) g :=
  restriction b w d P.mark (P.maps j g e).2

theorem Packet.coordinates (P : q.Packet H D N t) (b : 0 < N) (w : n ∣ N)
    (d : marked n t r) (j : Slot ι) {g : G} (e : (g : G ⧸ lock H N P.r) = P.coset j)
    {h : ι → ℕ} (v : sends n r h g) :
    (fun i => (h i : ZMod n)) = q.atSample D j :=
  uniqueness (Nat.pos_of_dvd_of_pos w b) d v (P.at_level b w d j e)

theorem Packet.row_identity (P : q.Packet H D N t) (b : 0 < N) (w : n ∣ N)
    (d : marked n t r) (j : Slot ι) {g : G} (e : (g : G ⧸ lock H N P.r) = P.coset j)
    {h : ι → ℕ} (v : sends n r h g) (u : Coords ι (ZMod n)) :
    q.act (fun i => (h i:ZMod n)) u none = q.table D u j := by
  rw [P.coordinates b w d j e v]
  rfl

theorem Packet.bound_on_images (P : q.Packet H D N t) (p : 0 < D) (b : 0 < N)
    (w : n ∣ N) [NeZero n] (d : marked n t r) {g : Slot ι → G}
    (e : ∀ j, (g j : G ⧸ lock H N P.r) = P.coset j) {h : Slot ι → ι → ℕ}
    (v : ∀ j, sends n r (h j) (g j)) (S : Finset (Coords ι (ZMod n))) :
    S.card ≤ D^(Fintype.card ι+2) *
      ∏ j, (S.image (fun u => q.act (fun i => (h j i:ZMod n)) u none)).card := by
  have l := fun j => P.row_identity b w d j (e j) (v j)
  simp only [l]
  exact q.projection_bound p S

end Shape

end Kummer
end FeedbackProof
end
