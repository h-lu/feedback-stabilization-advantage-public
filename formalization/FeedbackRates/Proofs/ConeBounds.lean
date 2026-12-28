module

public import FeedbackRates.Proofs.ConeRings

/-!
# The truncation of a cone carries the same degree bound in the auxiliary variables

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

/-- The excess degree in the second pair of variables above the first. -/
def excess (D : ℕ) (p : Poly) :=
  ∀ i, ∀ j ∈ (p.coeff i).coeff.support, j ≤ i + (D,D)

theorem excess_one : excess 0 1 := by
  intro i j h
  rw [one_eq,coeff_single,Finsupp.single_apply] at h
  split at h
  · rw [one_eq] at h
    rw [← atom_support h]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  simp at h

theorem excess_atom {i : Point} {p : Coef} (h : deg p D) : excess D (single i p) := by
  intro a j g
  rw [coeff_single,Finsupp.single_apply] at g
  split at g
  · exact (h _ g).trans ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩
  simp at g

theorem excess_sum {s : Finset ι} {f : ι → Poly} (h : ∀ j ∈ s, excess D (f j)) :
    excess D (∑ i ∈ s, f i) := by
  intro i j g
  rw [coeff_sum_at] at g
  obtain ⟨k,u,t⟩ := sum_support g
  exact h _ u i j t

theorem excess_mul {M : ℕ} {p q : Poly} (a : excess D p) (b : excess M q) :
    excess (D+M) (p*q) := by
  intro i j h
  rw [coeff_mul_at] at h
  obtain ⟨l,_,g⟩ := sum_support h
  obtain ⟨k,_,f⟩ := sum_support g
  split at f
  · rename_i e
    obtain ⟨x,u,y,v,rfl⟩ := mul_support f
    have s : x+y ≤ l+(D,D) + (k+(M,M)) :=
      ⟨Nat.add_le_add (a _ _ u).1 (b _ _ v).1,Nat.add_le_add (a _ _ u).2 (b _ _ v).2⟩
    rwa [add_add_add_comm,e,show ((D,D)+(M,M):Point) = (D+M,D+M) from rfl] at s
  simp at f

theorem excess_pow {p : Poly} (h : excess 0 p) (n : ℕ) : excess 0 (p^n) := by
  induction n with
  | zero => simpa using excess_one
  | succ n ih =>
    rw [pow_succ]
    exact excess_mul ih h

theorem excess_expand {P : Pattern D} (h : small P) {F : Poly} (t : excess 0 F) :
    excess D (expand P F) :=
  excess_sum fun i _ => excess_mul (excess_atom (h i)) (excess_pow t _)

def low (p : Ring2 R) (N : ℕ) := ∀ i ≤ (N,N), p.coeff i = 0

theorem low_of_box {p : Ring2 R} (h : ∀ j : Box N, p.coeff (xy j) = 0) : low p N := by
  intro i g
  obtain ⟨j,rfl⟩ := lift_box g
  exact h j

theorem zero_of_deg {p : Ring2 R} (h : deg p D) (g : low p D) : p = 0 := by
  apply coeff_injective
  ext i
  rw [coeff_zero,Finsupp.zero_apply]
  by_contra e
  exact e (g _ (h i (Finsupp.mem_support_iff.mpr e)))

theorem low_of_rect {p : Poly} (t : excess D p)
    (g : ∀ i : Box N, ∀ j : Box (N+D), (p.coeff (xy i)).coeff (xy j) = 0) : low p N := by
  apply low_of_box
  intro i
  apply zero_of_deg _ (low_of_box (g i))
  intro j h
  exact (t _ j h).trans ⟨Nat.add_le_add_right (inside i).1 D,Nat.add_le_add_right (inside i).2 D⟩

end Cone
end FeedbackProof
end
