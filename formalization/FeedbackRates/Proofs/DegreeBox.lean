module

public import FeedbackRates.Proofs.LogAlternatives
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Two-variable degree filtration and its Hilbert function

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

abbrev Ring2 := MvPolynomial (Fin 2) ℝ
abbrev Power := Fin 2 →₀ ℕ
abbrev Box (D : ℕ) := restrictDegree (Fin 2) ℝ D

def extent (p : Ring2) := max (degreeOf 0 p) (degreeOf 1 p)

variable {p q : Ring2}

theorem inside : p ∈ Box D ↔ ∀ i, degreeOf i p ≤ D := by
  simp only [Box,mem_restrictDegree,degreeOf_le_iff]
  exact ⟨fun e i a h => e a h i,fun e a h i => e i a h⟩

theorem in_box : p ∈ Box D ↔ extent p ≤ D := by
  rw [inside,extent,max_le_iff,Fin.forall_fin_two]

def region (d : Fin 2 → ℕ) := {a : Power | ∀ i, a i ≤ d i}
abbrev Rect (d : Fin 2 → ℕ) := restrictSupport ℝ (region d)

theorem rectangle {d : Fin 2 → ℕ} : p ∈ Rect d ↔ ∀ i, degreeOf i p ≤ d i := by
  simp only [Rect,mem_restrictSupport_iff,Set.subset_def,degreeOf_le_iff,region,Set.mem_ofPred]
  exact ⟨fun e i a h => e a h i,fun e _ h i => e i _ h⟩

def label_equiv (d : Fin 2 → ℕ) : region d ≃ (Fin (d 0+1) × Fin (d 1+1)) :=
    { toFun := fun a => (⟨a.val 0,Nat.lt_succ_iff.mpr (a.property 0)⟩,
      ⟨a.val 1,Nat.lt_succ_iff.mpr (a.property 1)⟩)
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm ![f.1.val,f.2.val],by
        rw [show region d = {a | ∀ i, a i ≤ d i} from rfl]
        simp [Fin.forall_fin_two]
        exact ⟨Nat.le_of_lt_succ f.1.isLt,Nat.le_of_lt_succ f.2.isLt⟩⟩
      left_inv := by intro a; ext i; fin_cases i <;> simp
      right_inv := by intro f; ext <;> simp }

instance (d : Fin 2 → ℕ) : Fintype (region d) := Fintype.ofEquiv _ (label_equiv d).symm

instance (d : Fin 2 → ℕ) : Module.Finite ℝ (Rect d) :=
  Module.Finite.of_basis (basisRestrictSupport ℝ (region d))

theorem rect_dim (d : Fin 2 → ℕ) : finrank ℝ (Rect d) = (d 0+1)*(d 1+1) := by
  change finrank ℝ (restrictSupport ℝ (region d)) = _
  rw [finrank_eq_card_basis (basisRestrictSupport ℝ (region d)),Fintype.card_congr (label_equiv d),
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem box_dim (D : ℕ) : finrank ℝ (Box D) = (D + 1)^2 := by
  rw [sq]
  exact rect_dim (fun _ => D)

theorem degree_bound {i : Fin 2} (h : p ∈ Box D) : degreeOf i p ≤ D := inside.mp h i

def limits (p : Ring2) := fun i => degreeOf i p
theorem own (p : Ring2) : p ∈ Rect (limits p) := rectangle.mpr fun _ => le_rfl

theorem mul_box {d e : Fin 2 → ℕ} (s : p ∈ Rect d) (k : q ∈ Rect e) :
    p*q ∈ Rect (d+e) :=
  rectangle.mpr fun i => (degreeOf_mul_le i p q).trans (Nat.add_le_add
    (rectangle.mp s i) (rectangle.mp k i))

theorem sub_box {d : Fin 2 → ℕ} (b : p ≠ 0) (u : p*q ∈ Rect (limits p+d)) : q ∈ Rect d := by
  by_cases c : q = 0
  · subst c; exact Submodule.zero_mem _
  apply rectangle.mpr
  intro i
  have v := rectangle.mp u i
  rw [degreeOf_mul_eq b c] at v
  exact Nat.le_of_add_le_add_left v

end Torus
end FeedbackProof
end
