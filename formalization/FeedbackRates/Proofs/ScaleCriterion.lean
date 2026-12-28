module

public import FeedbackRates.Proofs.ScalePropagation

/-!
# A necessary condition for an exceptional input, expressed entirely by rational tests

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

open Polynomial
variable {p : ι → ℤ[X]} {α M σ D : ℝ} {j : ℕ}

open Spectrum
variable {L : ℕ} {A : ℝ}

open Spectrum.Level
namespace Dyadic
variable {J r : ℕ}

open LogTest

variable {q : Query}

theorem passes_of_transfer (h : queryData q) (v : transfers (table q) n R) : passes q R n := by
  intro d a
  apply reads.real.mpr
  have y : shift (sites n) (fun i => (d i:ℝ)) (table q) =
      fun i => (d i:ℝ) * Patch.power q (sites n i) := by
    funext i
    rw [shift,table.eval h]
  rw [tests,← y]
  exact v _ a.valid

theorem consequence (h : queryData q) (e : exceptionAt q) :
    ∃ J : ℕ, 0 < J ∧ ∃ᶠ r : ℕ in atTop, (∃ d, allowed (power r) d) ∧
      passes q (order J r) (power r) := by
  have p (i : Fin 4) : 0 < table q i := Real.log_pos (by exact_mod_cast query_pos h i)
  have r : table q 1 / table q 0 = table q 3 / table q 2 := e.1
  have y : cone (table q) := by
    rw [cone,mul_comm]
    exact ((div_eq_div_iff (p 0).ne' (p 2).ne').mp r).symm
  obtain ⟨J,u,v⟩ := exists_order (p 0).ne' y
    (fun i => rational_log (query_pos h i)) (necessary q h e).1
  exact ⟨J,u,v.mono fun _ a => ⟨a.1,passes_of_transfer h a.2⟩⟩

def failure (q : Query) (n R : ℕ) : Prop :=
  ∃ d, allowed n d ∧ ¬ reads q (sites n) d R

def separation :=
  ∀ q : Query, queryData q → ¬ test q → ∀ J : ℕ, 0 < J →
    ∀ᶠ r : ℕ in atTop, failure q (power r) (order J r)

theorem sufficient (k : separation) : Rigidity := by
  rw [rigidity_iff]
  intro q h e
  obtain ⟨J,u,v⟩ := consequence h e
  obtain ⟨r,⟨_,g⟩,d,b,y⟩ := (v.and_eventually (k q h e.2 J u)).exists
  exact y (g d b)

end Dyadic

end LogMatrix.Patch
end FeedbackProof
end
