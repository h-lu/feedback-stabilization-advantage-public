module

public import FeedbackRates.Proofs.RefinedFractions

/-!
# Exact equality comparison on a computable separation promise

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

@[fun_prop] theorem c_amount : Computable amount := by
  let f (i : ℕ) := digits (rat i).num.natAbs + digits (rat i).den
  have x : Computable f := natAdd (count_digits.comp (reduced_num.comp comp_rat))
    (count_digits.comp (reduced_den.comp comp_rat))
  refine (show Computable (fun q : Query =>
      8 + (f q.1 + f q.2.2.1 + f q.2.1 + f q.2.2.2)) from
    natAdd (Computable.const _) (natAdd (natAdd (natAdd (x.comp Computable.fst)
      (x.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))) (x.comp (Computable.fst.comp Computable.snd)))
      (x.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))).of_eq ?_
  intro q
  simp only [amount,Fin.sum_univ_four]
  rfl

@[fun_prop] theorem c_ratio : Computable ratio := by unfold ratio; fun_prop

@[fun_prop] theorem c_threshold : Computable threshold := by unfold threshold; fun_prop

theorem cuts : Both queryData discrepancy := by
  have h : Both queryData (fun q => log (rat q.2.2.1) / log (rat q.1)) :=
    ratio_cut (by fun_prop) (by fun_prop) (fun _ h => h.2.2.1) (fun _ h => h.1)
  have r : Both queryData (fun q => log (rat q.2.2.2) / log (rat q.2.1)) :=
    ratio_cut (by fun_prop) (by fun_prop) (fun _ h => h.2.2.2) (fun _ h => h.2.1)
  exact h.sub r

def guarded (l : Query → ℚ) (q : Query) :=
  queryData q ∧ (coincident q ∨ (l q:ℝ) ≤ |discrepancy q|)

theorem sw (c : Computable l) :
    Semi queryData fun q => |discrepancy q| < (l q:ℝ) :=
  cuts.abs.2.atQ Computable.id (fun _ => id) c

theorem decide_with (c : Computable l) (v : ∀ q, queryData q → 0 < l q) :
    decides (guarded l) coincident ∧ decides (guarded l) lessLog := by
  refine from_equality (fun _ h => h.1)
    ((sw c).congr (fun _ h => h.1) (fun q h => ?_))
  refine ⟨fun a => h.2.resolve_right a.not_ge,fun e => ?_⟩
  rw [discrepancy_zero.mpr e,abs_zero]
  exact_mod_cast v q h.1

theorem uniform :
    decides (guarded (threshold ∘ amount)) coincident ∧
    decides (guarded (threshold ∘ amount)) lessLog :=
  decide_with (c_threshold.comp c_amount) fun q _ => threshold_pos (small_number q)

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
