module

public import FeedbackRates.Proofs.HermiteExceptions
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# An algebraically independent pair of actual logarithms in every exceptional query

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}
open IntermediateField Module

theorem pair (p : Transcendental ℚ x) (q : Transcendental (base x) y) :
    AlgebraicIndependent ℚ ![x,y] := by
  have v : AlgebraicIndepOn ℚ ![x,y] ({0} : Set (Fin 2)) :=
    (algebraicIndependent_singleton_iff (⟨0,rfl⟩ : ↥({0} : Set (Fin 2)))).mpr p
  have h := v.insert (i:=1) (by
    rw [Set.image_singleton]
    exact IntermediateField.transcendental_adjoin_iff.mp q)
  let f (i : Fin 2) : ↥(insert (1:Fin 2) ({0} : Set (Fin 2))) :=
    ⟨i,by fin_cases i <;> simp⟩
  exact AlgebraicIndependent.comp h f (fun i j e => congrArg Subtype.val e)

theorem scaled (p : Transcendental ℚ α) (q : Transcendental (base α) x) :
    AlgebraicIndependent ℚ ![x,α*x] := by
  have h := pair p q
  have t : Transcendental ℚ x := h.transcendental 1
  refine pair t ?_
  have k := h.transcendental_adjoin (i:=0) (s:={1}) (by simp)
  rw [Set.image_singleton] at k
  have m : Transcendental (base x) α := IntermediateField.transcendental_adjoin_iff.mpr k
  intro e
  apply m
  have a := e.mul (is_base x).inv
  rwa [mul_assoc,mul_inv_cancel₀ t.ne_zero,mul_one] at a

open LogTest Eff

def independentPairs (q : Query) :=
  AlgebraicIndependent ℚ ![Patch.table q 0,Patch.table q 1] ∨
    AlgebraicIndependent ℚ ![Patch.table q 2,Patch.table q 3]

theorem actual {q : Query} (h : queryData q) (e : exceptionAt q) : independentPairs q := by
  have k (i : Fin 4) : Patch.table q i ≠ 0 :=
    (Real.log_pos (by exact_mod_cast Patch.query_pos h i : (1:ℝ) < Patch.bases q i)).ne'
  have a := (exceptional_cone h e).2.2
  rcases exception h e with l | r
  · have t := scaled a l
    rw [direction,div_mul_cancel₀ _ (k 0)] at t
    exact .inl t
  have t := scaled a r
  rw [show direction q = Patch.table q 3 / Patch.table q 2 from e.1,div_mul_cancel₀ _ (k 2)] at t
  exact .inr t

def dependent (q : Query) := queryData q ∧ ¬ independentPairs q

theorem decide_dependent :
    decides dependent coincident ∧ decides dependent lessLog := by
  have e : decides dependent coincident := (decides.of_comp ctest).iff fun q h =>
    ⟨sound q h.1,fun p => not_not.mp fun n => h.2 (actual h.1 ⟨p,n⟩)⟩
  have l : Semi dependent lessLog := query_cuts.1.congr (fun _ h => h.1) fun _ _ => Iff.rfl
  have r : Semi dependent (fun q => ¬lessLog q ∧ ¬coincident q) :=
    query_cuts.2.congr (fun _ h => h.1) fun _ _ => Iff.rfl
  exact ⟨e,semi_both l ((r.or e.sides.1).iff fun _ _ =>
    ⟨fun h => h.elim And.left Eq.not_lt,
      fun h => or_iff_not_imp_right.mpr (And.intro h)⟩)⟩

end Hermite
end LogMatrix
end FeedbackProof
end
