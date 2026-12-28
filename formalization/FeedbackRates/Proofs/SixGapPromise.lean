module

public import FeedbackRates.Proofs.SixGapPlane

/-!
# Exact comparison if one direction has an independent companion

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

open LogMatrix.Patch.Contact.Divided
open Eff LogTest
variable {Q : Query} {f : Query → ℕ} {i j : Fin 4}

def shared (N : ℕ) (Q : Query) :=
  let t := Patch.table Q
  ¬(solo N (t 0) (t 1) ∧ solo N (t 2) (t 3) ∧ solo N (t 0) (t 2) ∧ solo N (t 1) (t 3))

theorem exact_shared (h : queryData Q) (b : Refined.amount Q ≤ N)
    (e : coincident Q) : shared N Q := by
  let t := Patch.table Q
  have k (i) : t i ≠ 0 := (Real.log_pos (base_lower h i)).ne'
  intro z
  have a : t 1/t 0*t 2 = t 3 := by
    rw [show t 1/t 0 = t 3/t 2 from e,div_mul_cancel₀ _ (k 2)]
  obtain ⟨i,f⟩ := z.1.2 (t 2) (entry h b 2) (by rw [a]; exact entry h b 3)
  exact z.2.2.1.1 ⟨i,by change (i:ℝ) = t 2 / t 0; rw [f]; exact (mul_div_cancel_right₀ _ (k 0)).symm⟩

theorem shared.outside (t : shared N Q) : ¬restricted N Q :=
  fun a => t ⟨a.1.1,a.2.1.1,a.2.2.1.1,a.2.2.2.1⟩

theorem near_iff (h : queryData Q) (b : Refined.amount Q ≤ N)
    (e : |Refined.discrepancy Q| ≤ cut N) : coincident Q ↔ shared N Q :=
  ⟨exact_shared h b,fun s => by_contra fun t => s.outside (all_four h b t e)⟩

theorem gap_iff (h : queryData Q) (b : Refined.amount Q ≤ N)
    (e : |Refined.discrepancy Q| ≤ cut N) : ¬coincident Q ↔ restricted N Q :=
  ⟨fun t => all_four h b t e,fun a t => (exact_shared h b t).outside a⟩

def promise (f : Query → ℕ) (Q : Query) :=
  queryData Q ∧ ¬restricted (max (Refined.amount Q) (f Q)) Q

theorem decide_on (c : Computable f) :
    decides (promise f) coincident ∧ decides (promise f) lessLog := by
  have g := c_cut.comp (natMax Refined.c_amount c)
  refine from_equality (fun _ h => h.1) ((Refined.sw g).congr (fun _ h => h.1) ?_)
  intro q h
  refine ⟨fun a => by_contra fun k => h.2 (all_four h.1 (le_max_left _ _) k a.le),fun e => ?_⟩
  rw [Refined.discrepancy_zero.mpr e,abs_zero]
  exact_mod_cast cut_pos _

theorem decide_shared (c : Computable f) :
    let D := fun q => queryData q ∧ shared (max (Refined.amount q) (f q)) q
    decides D coincident ∧ decides D lessLog := by
  have a := decide_on c
  exact ⟨a.1.comp Computable.id (fun _ h => ⟨h.1,h.2.outside⟩),
    a.2.comp Computable.id (fun _ h => ⟨h.1,h.2.outside⟩)⟩

end Torus.SixGap
end FeedbackProof
end
