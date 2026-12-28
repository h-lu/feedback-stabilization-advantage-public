module

public import FeedbackRates.Proofs.SixGapWindow

/-!
# Bounded-height isolation and the arithmetic decision obstruction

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
open Refined
variable {F : ℕ × Query → ℕ} {K : ℕ}

def window (F : ℕ × Query → ℕ) (K : ℕ) (q : Query) :=
  Refined.missed F K q ∧ ∀ N, amount q ≤ N → N ≤ Refined.scale F K q →
    |discrepancy q| < cut N ∧ restricted N q

theorem strengthen (u : Refined.missed (raiseBudget F) K Q) : window F K Q := by
  have h := (small_number Q).trans (le_max_left (amount Q) (F (K,Q)))
  refine ⟨⟨u.1,u.2.1,u.2.2.1,u.close (le_max_left _ _) ?_⟩,fun _ => restrict_interval u⟩
  exact (increase (N:=Refined.scale F K Q) (by exact le_trans (by decide) h)).trans
    (le_max_right _ _)

theorem narrow_windows (w : ¬gapProcedure) (c : Computable F) :
    ∃ r : ℕ → Query, Computable r ∧ StrictMono (amount ∘ r) ∧
      ∀ i : ℕ, window F (2^(amount (r i))) (r (i+1)) := by
  obtain ⟨r,b,d,u⟩ := Refined.running w (raise_comp c)
  exact ⟨r,b,d,fun i => strengthen (u i)⟩

theorem criterion :
    ¬gapProcedure ↔ ∀ F : ℕ × Query → ℕ, Computable F →
      ∃ r : ℕ → Query, Computable r ∧ StrictMono (amount ∘ r) ∧
        ∀ i : ℕ, window F (2^(amount (r i))) (r (i+1)) := by
  refine ⟨fun w _ c => narrow_windows w c,fun u => Refined.equivalence.mpr ?_⟩
  intro F c
  obtain ⟨r,b,d,u⟩ := u F c
  exact ⟨r,b,d,fun i => (u i).1⟩

theorem isolated_windows (w : ¬gapProcedure) (c : Computable F) :
    ∃ r : ℕ → Query, Computable r ∧ StrictMono (amount ∘ r) ∧
      ∀ i : ℕ, let q := r (i+1)
        let K := 2^(amount (r i))
        queryData q ∧ ¬coincident q ∧
        (∃ j p, p.Prime ∧ K < p ∧
          (p ∣ (Patch.bases q j).num.natAbs ∨ p ∣ (Patch.bases q j).den)) ∧
        ∀ N, amount q ≤ N → N ≤ max (amount q) (F (K,q)) →
          |discrepancy q| < cut N ∧ restricted N q := by
  obtain ⟨r,b,d,u⟩ := narrow_windows w c
  exact ⟨r,b,d,fun i =>
    ⟨(u i).1.1,(u i).1.2.2.1,Refined.not_bounded (u i).1.2.1,(u i).2⟩⟩

end Torus.SixGap
end FeedbackProof
end
