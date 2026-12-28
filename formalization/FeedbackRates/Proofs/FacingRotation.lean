module

public import FeedbackRates.Proofs.FacingOrbits

/-!
# Charging the totient of every reduced rotation to the same minor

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

namespace Facing
open Matrix Estimate Clock Transfer
variable {B K Y δ ε : ℝ} {z w : A} {r : ι → A} {t : ι → ℝ}
variable {Z : Sq A m} {τ g : G}

variable {κ : Type} [Fintype κ] {l : κ → ℕ}

abbrev Rotations (l : κ → ℕ) := Σ j, ↥(primitiveRoots (l j) A)

def twist (v : Rotations l) : A := v.2.val

omit [Fintype κ] in
theorem order (p : 0 < n) (a : ∀ j, l j * l j ∣ n) (v : Rotations l) :
    IsPrimitiveRoot (twist v) (l v.1) :=
  (mem_primitiveRoots (Nat.pos_of_dvd_of_pos
    ((dvd_mul_right _ _).trans (a v.1)) p)).mp v.2.property

omit [Fintype κ] in
theorem different (p : 0 < n) (a : ∀ j, l j * l j ∣ n)
    (h : Function.Injective l) : Function.Injective (twist (l:=l)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have u := order p a ⟨i,x⟩
  rw [e] at u
  have q : i = j := h (u.unique (order p a ⟨j,y⟩))
  subst j
  have f : x = y := Subtype.ext e
  rw [f]

def taxed (z : A) (τ : G) (Z : Sq A m) (ε : ℝ) (L : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ w : A, IsPrimitiveRoot w d → ∀ g : G, g z = z*w →
    loses (L d) ε Z g ∨ loses (L d) ε Z (g*τ)

theorem weighted (p : 0 < n) (h : IsPrimitiveRoot z n)
    (a : ∀ j, l j * l j ∣ n) (y : Function.Injective l)
    (q : 0 < m) (b : 0 ≤ B) (e : 0 ≤ ε) (c : controlled Z B)
    {L : ℕ → ℝ} (k : ∀ j, 0 ≤ L (l j))
    (s : ∀ j, taxed z τ Z ε L (l j)) :
    ε * (∑ j, (l j).totient * L (l j)) ≤ n.totient * (2 * tariff B m) := by
  classical
  have := finite_stabilizer_index z
  choose v f using fun i : Rotations l =>
    turn p h (short_turn p h (a i.1) (order p a i))
  have u : Function.Injective fun i => (v i : G ⧸ MulAction.stabilizer G z) := by
    intro i j d
    have w := coset_eq.mp d
    rw [f,f] at w
    exact different p a y (mul_left_cancel₀ (h.isUnit p.ne').ne_zero w)
  have y' := charge (L:=fun i : Rotations l => L (l i.1)) (τ:=τ) q b e c u
    (fun i => k _) (fun i g x => s i.1 _ (order p a i) g ((coset_eq.mp x).trans (f i)))
  have w : (∑ i : Rotations l, L (l i.1)) = ∑ j, (l j).totient * L (l j) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      count p h ((dvd_mul_right _ _).trans (a j))]
  rw [w] at y'
  exact y'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (orbit_bound p h))
    (mul_nonneg (by norm_num) (tariff_nonneg b _)))

end Facing
end Kummer
end FeedbackProof
end
