module

public import FeedbackRates.Proofs.RefinedSearch
public import FeedbackRates.Proofs.DecisionEquivalence

/-!
# Quantitative form of the unresolved uniform decision obligation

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

namespace Divided
variable {p G D : ℕ}

namespace Refined
open Real (sqrt)
variable {C : ℕ}

open Eff Computable LogTest
variable {q : Query} {u : ℚ}
variable {budgetFn : Query → ℕ} {l : Query → ℚ}

def gapProcedure :=
  ∃ f : Query → ℕ, Computable f ∧ ∀ q, queryData q → separatesAt q (f q)

theorem comparison : gapProcedure ↔ Semi queryData exceptionAt := by
  rw [residual_iff]
  refine ⟨?_,precision⟩
  rintro ⟨f,c,z⟩
  refine (sw (c_threshold.comp c)).iff fun q h => ?_
  obtain ⟨v,w⟩ := z q h
  refine ⟨fun x => w.resolve_right x.le.not_gt,fun e => ?_⟩
  rw [discrepancy_zero.mpr e,abs_zero]
  exact_mod_cast threshold_pos ((small_number _).trans v)

theorem line_problem : gapProcedure ↔
  (decides queryData lessLog ∧
  decides queryData (fun q => Real.log (rat q.2.2.1) / Real.log (rat q.1) =
    Real.log (rat q.2.2.2) / Real.log (rat q.2.1)) ∧
  decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict ∧
  decides lineData blockStrict ∧
  decides lineData (fun x => F (extend (plane x.1) (extras x)) = FeedbackProof.L (extend (plane x.1) (extras x)))) :=
  comparison.trans line_criterion

theorem triangular_problem : gapProcedure ↔
  (decides orderThree equal ∧ decides orderThree strict ∧
    decides threeSeparated equal ∧ decides threeSeparated strict) :=
  comparison.trans triple_criterion

theorem precision_obstruction (w : ¬gapProcedure) (c : Computable budgetFn)
    (b : ∀ q, queryData q → amount q ≤ budgetFn q) :
    ∃ q, queryData q ∧ ¬coincident q ∧ |discrepancy q| < (threshold (budgetFn q):ℝ) := by
  by_contra! y
  refine w (comparison.mpr (residual_iff.mpr ((sw (c_threshold.comp c)).iff ?_)))
  intro q h
  refine ⟨fun i => by_contra (fun a => i.not_ge (y q h a)),fun e => ?_⟩
  rw [discrepancy_zero.mpr e,abs_zero]
  exact_mod_cast threshold_pos ((small_number _).trans (b _ h))
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
