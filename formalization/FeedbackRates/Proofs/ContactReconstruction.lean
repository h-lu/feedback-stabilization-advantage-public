module

public import FeedbackRates.Proofs.ContactSlices

/-!
# Uniqueness at the side length in the normal coordinate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


theorem moment {c : Point n → ℝ}
    (h : depth (lattice n) c L (side n)) (k : List (Fin 4))
    (s : ℕ) (b : k.length < L) :
    ∑ i, c i * word (lattice n) i k * ((i 3).val:ℝ)^s = 0 := by
  have z : depth (lattice n) (weight (lattice n) c s) L L := by
    intro e _ j x y
    refine Eq.trans ?_ (all_powers h (s+e+1) (s+e) (by omega) j x y)
    apply Finset.sum_congr rfl
    intro i _
    simp only [weight,pow_add,mul_assoc]
  refine Eq.trans ?_ (complete z b b)
  apply Finset.sum_congr rfl
  intro i _
  unfold weight lattice
  ring

theorem reconstruct {c : Point n → ℝ}
    (h : depth (lattice n) c (3*side n) (side n)) : c = 0 := by
  apply split (a:=fun i => i 0) (b:=fun i => i 1)
    (x:=fun i => i 2) (y:=fun i => i 3)
  · intro i j e
    simp only [Prod.mk.injEq] at e
    funext p
    fin_cases p
    exact e.1
    exact e.2.1
    exact e.2.2.1
    exact e.2.2.2
  intro j m k u r v s _
  let f : List (Fin 4) := List.replicate j 0 ++ List.replicate k 1 ++ List.replicate r 2
  have y := moment h f s (by simp only [f,List.length_append,List.length_replicate]; omega)
  simpa [word,lattice,f,mul_assoc] using y

end Contact
end LogMatrix.Patch
end FeedbackProof
end
