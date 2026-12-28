module

public import FeedbackRates.Proofs.ScaleResultant

/-!
# Coprimality over the rational numbers and a closest-root alternative

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

theorem resultant_nonzero (r : Irreducible p) (u : p.natDegree ≠ 0)
    (h : ¬p ∣ q) : p.resultant q ≠ 0 := by
  let f := Int.castRingHom ℚ
  have i : Irreducible (p.map f) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (r.isPrimitive u)).mp r
  have n : ¬p.map f ∣ q.map f :=
    mt (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast p q (r.isPrimitive u)).mpr h
  have y := resultant_ne_zero _ _ (i.coprime_iff_not_dvd.mpr n)
  rw [natDegree_map_eq_of_injective f.injective_int, natDegree_map_eq_of_injective f.injective_int,
    resultant_map_map] at y
  intro e
  simp [e] at y

theorem resultant_norm (r : p.resultant q ≠ 0) :
    1 ≤ ‖(overC p).resultant (overC q)‖ := by
  rw [degree_over,degree_over,overC,overC,resultant_map_map,algebraMap_int_eq,eq_intCast,
    Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs r

theorem closest (hp : P.natDegree ≠ 0) (z : ℂ) (Q : ℂ[X]) :
    (∃ w ∈ P.roots, ∀ u ∈ Q.roots, ‖z-w‖ ≤ ‖z-u‖) ∨
    (∃ w ∈ Q.roots, ∀ u ∈ P.roots, ‖z-w‖ ≤ ‖z-u‖) := by
  have h : P.roots + Q.roots ≠ 0 := by
    intro e
    have m := congrArg Multiset.card e
    rw [Multiset.card_add, Multiset.card_zero,← (IsAlgClosed.splits P).natDegree_eq_card_roots] at m
    omega
  obtain ⟨w,l,y⟩ := Multiset.exists_min_image (fun a => ‖z-a‖) h
  rcases Multiset.mem_add.mp l with r|r
  · exact Or.inl ⟨w,r,fun a b => y _ (Multiset.mem_add.mpr (Or.inr b))⟩
  exact Or.inr ⟨w,r,fun a b => y _ (Multiset.mem_add.mpr (Or.inl b))⟩

end Spectrum
end LogMatrix
end FeedbackProof
end
