module

public import FeedbackRates.Proofs.QuadraticLevels

/-!
# Short congruences suffice for the graded measurements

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
variable (q : Shape ι) [Fintype ι]

theorem value_scale (c : R) (v : Coords ι R) (x : ι → R) :
    q.value (fun i => c * v i) x = c * q.value v x := by
  simp only [value,mul_add,Finset.mul_sum,mul_assoc]

theorem value_mod {x y : ι → ℤ} (e : (fun i => (x i : ZMod n)) = (fun i => (y i : ZMod n)))
    (u : Coords ι ℤ) :
    ((q.value u x:ℤ) : ZMod n) = ((q.value u y:ℤ) : ZMod n) := by
  have f : ∀ i, (x i:ZMod n) = (y i:ZMod n) := congrFun e
  simp [value,quad,f]

theorem congruence {x y : ι → ℤ}
    (e : (fun i => (x i : ZMod n)) = (fun i => (y i : ZMod n))) (N : ℕ) :
    level ι κ N ⊓ q.test κ x (N*n) = level ι κ N ⊓ q.test κ y (N*n) := by
  have aux : ∀ u ∈ level ι κ N, ∀ a, ((N*n:ℕ):ℤ) ∣ q.value (u a) y - q.value (u a) x := by
    intro u h a
    choose v hv using (level_mem _ _).mp h a
    have b : u a = fun i => (N:ℤ) * v i := funext hv
    rw [Nat.cast_mul,b,value_scale,value_scale,← mul_sub]
    exact mul_dvd_mul_left _ ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (q.value_mod e v))
  apply le_antisymm
  · rintro u ⟨b,h⟩
    exact ⟨b,fun a => (dvd_sub_left (h a)).mp (aux u b a)⟩
  rintro u ⟨b,h⟩
  exact ⟨b,fun a => (dvd_sub_right (h a)).mp (aux u b a)⟩

def piece (s : Size (Copies ι κ)) (n k : ℕ) (x : ι → ℤ) :=
  s.cost (level ι κ (n^k)) (q.test κ x (n^(k+1)))

theorem piece_eq (s : Size (Copies ι κ)) (k : ℕ) {x y : ι → ℤ}
    (e : (fun i => (x i: ZMod n)) = (fun i => (y i: ZMod n))) :
    q.piece s n k x = q.piece s n k y := by
  rw [piece,piece,Size.cost,Size.cost,pow_succ,q.congruence e]

theorem pieces_le (s : Size (Copies ι κ)) (n L : ℕ) (x : ι → ℤ) :
    ∑ k ∈ Finset.range L, q.piece s n k x ≤
      s.val ⊤ - s.val (q.test κ x (n^L)) := by
  have a : q.test κ x (n^0) = ⊤ := by
    apply top_unique
    intro u _ i
    simp
  have r := s.cost_sum (fun k => level ι κ (n^k)) (fun k => q.test κ x (n^k))
    (fun _ => q.le_test _ _) (fun k => q.test_mono x (pow_dvd_pow n k.le_succ)) L
  rwa [Size.total,a] at r

variable [DecidableEq ι] {q} {H : Subgroup G}

theorem Packet.piece_eq (P : q.Packet H D N t) (b : 0 < N) (w : n ∣ N)
    (d : marked n t r) (s : Size (Copies ι κ)) (k : ℕ) (j : Slot ι) {g : G}
    (e : (g : G ⧸ lock H N P.r) = P.coset j) {h : ι → ℕ} (v : sends n r h g) :
    q.piece s n k (fun i => (h i:ℤ)) = q.piece s n k (q.atSample D j) := by
  apply q.piece_eq
  funext i
  simpa [atSample] using congrFun (P.coordinates b w d j e v) i

end Shape

end Kummer
end FeedbackProof
end
