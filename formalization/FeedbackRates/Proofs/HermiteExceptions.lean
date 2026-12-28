module

public import FeedbackRates.Proofs.HermiteTheorem
public import FeedbackRates.Proofs.LogAlternatives

/-!
# Restrictions on exceptional logarithms, including the three-logarithm chain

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

theorem is_base (x : ℝ) : IsAlgebraic (base x) x :=
  isAlgebraic_algebraMap (A:=ℝ) (⟨x,include_x x⟩ : base x)

theorem alternative (a : Transcendental ℚ α)
    (k : y ≠ 0) (d : Irrational (x/y))
    (p : rationalExp x) (q : rationalExp y)
    (s : rationalExp (α*x)) (u : rationalExp (α*y)) :
    Transcendental (base α) x ∨ Transcendental (base α) y := by
  rw [Transcendental,Transcendental,← not_and_or]
  rintro ⟨m,n⟩
  refine transcendence a (logs_indep (x:=α) one_ne_zero (by simpa using a.irrational))
    (logs_indep k d) ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j
    · exact s
    · exact u
    · simpa using p
    · simpa using q
  · intro i
    fin_cases i
    · exact is_base α
    exact isAlgebraic_one
  intro j
  fin_cases j
  · exact m
  exact n

theorem chain (a : Transcendental ℚ α) (h : x ≠ 0)
    (p : rationalExp x) (q : rationalExp (α*x)) (s : rationalExp (α*(α*x))) :
    Transcendental (base α) x := by
  have g : Irrational ((α*x)/x) := by rw [mul_div_cancel_right₀ _ h]; exact a.irrational
  intro e
  exact (alternative a h g q p s q).elim (fun m => m ((is_base _).mul e)) (fun m => m e)

open LogTest

theorem exception {q : Query} (h : queryData q) (e : exceptionAt q) :
    Transcendental (base (direction q)) (Patch.table q 0) ∨
    Transcendental (base (direction q)) (Patch.table q 2) := by
  have k (i : Fin 4) : Patch.table q i ≠ 0 :=
    (Real.log_pos (by exact_mod_cast Patch.query_pos h i : (1:ℝ) < Patch.bases q i)).ne'
  have v (i : Fin 4) : rationalExp (Patch.table q i) := rational_log (Patch.query_pos h _)
  refine alternative (exceptional_cone h e).2.2 (k _) (necessary q h e).2.1.irrational
    (v _) (v _) ?_ ?_
  · rw [direction,div_mul_cancel₀ _ (k 0)]
    exact v _
  rw [show direction q = Patch.table q 3 / Patch.table q 2 from e.1,div_mul_cancel₀ _ (k 2)]
  exact v _
end Hermite
end LogMatrix
end FeedbackProof
end
