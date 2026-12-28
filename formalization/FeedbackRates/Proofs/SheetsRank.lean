module

public import FeedbackRates.Proofs.SheetsRows

/-!
# A joint bound on rational rank at all orders and all admissible points

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

open LogMatrix.Patch.Contact
open Contact.Divided
open Contact.Divided.Refined (ratio ratio_pos digits_positive digits_one)
variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
variable {l : Cell} {R : Cell → ℚ} {F : κ → Cell → ℚ}

open Matrix

def columns (w : ι → Cell) (F : κ → Cell → ℚ) : Matrix κ ι ℚ :=
  .of fun j i => F j (w i)

theorem mixed (v : 0 < N) (h : N ≤ C) (z : 0 < n)
    (y : ∀ i, box (side N C n) (w i)) (u : Fintype.card ι ≤ (side N C n)^4)
    (s : ∀ j, kills N C n (F j)) :
    4 * (columns w F).rank ≤ 3 * (side N C n)^4 := by
  classical
  obtain ⟨σ,g,inj,e,i⟩ := exists_linearIndependent' ℚ (columns w F).col
  let : Fintype σ := Fintype.ofInjective g inj
  rw [Matrix.rank_eq_finrank_span_cols,← e,finrank_span_eq_card i]
  by_contra! r
  have k := (Fintype.card_le_of_injective g inj).trans u
  obtain ⟨a,m⟩ := many v h z rfl (fun j => y (g j)) r k
  have t := Fintype.linearIndependent_iff.mp i (fun j => (a j:ℚ)) (by
    funext j
    rw [Finset.sum_apply,Pi.zero_apply]
    exact s j (w:=w ∘ g) (fun l => y (g l)) k m)
  exact m.1 (funext fun j => Int.cast_eq_zero.mp (t j))

def fits (N C n : ℕ) (F : κ → Cell → ℚ) : Prop :=
  4 * (columns (cells (side N C n)) F).rank ≤ 3 * (side N C n)^4

theorem fits_of_kills (v : 0 < N) (h : N ≤ C) (z : 0 < n)
    (s : ∀ j, kills N C n (F j)) : fits N C n F :=
  mixed v h z (Divided.covers _) (count _).le s

theorem witnesses (v : 0 < N) (h : N ≤ C) (z : 0 < n)
    (s : ∀ j, kills N C n (F j)) :
    ∃ c : Grid (side N C n) → ℤ,
      admissible (cells _) (side N C n) (unitSide C n) C n c ∧
        (columns (cells (side N C n)) F) *ᵥ (fun i => (c i:ℚ)) = 0 := by
  obtain ⟨c,m⟩ := supply v h z rfl
  refine ⟨c,m,funext fun j => ?_⟩
  rw [Matrix.mulVec,dotProduct_comm]
  exact s j (Divided.covers _) (count _).le m

end Sheets
end Kummer
end FeedbackProof
end
