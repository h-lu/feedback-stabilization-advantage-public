module

public import FeedbackRates.Proofs.SheetsSubstitute

/-!
# Uniform rational inequalities attached to one putative logarithmic relation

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
variable [DecidableEq ρ] {Q : Shape ρ}

/-- Every witness for an individual row involves only rational and integer arithmetic. -/
inductive accepts (Q : Shape ρ) (q : ρ → ℚ) (D N C n : ℕ) : (Cell → ℚ) → Prop
  | moment {e : ℕ} (a : e ≤ 4*n) (j x y : Fin (12*C*side N C n+4*n)) :
      accepts Q q D N C n (momentRow e j x y)
  | ratio {b : ℕ} {E : Fin 4 → ρ → ℕ} {l : Cell}
      (v : 0 < b) (k : b ≤ N) (a : affordable E q N C)
      (j : permits Q E) (x : Divided.width l ≤ 4*n) (d : ρ → ℕ) :
      accepts Q q D N C n (traceRow E q b d l)
  | residue {b : ℕ} [NeZero b] {E : Fin 4 → ρ → ℕ} {l : Cell}
      (k : b ≤ N) (a : affordable E q N C)
      (j : permits Q E) (x : Divided.width l ≤ 4*n) (u : D.Coprime b) (d : ρ → Fin b) :
      accepts Q q D N C n (splitRow E q b d l)

theorem simultaneous (u : ∀ i, exp (f i) = q i)
    (p : ∀ i, 0 < f i) (h : LinearIndependent ℚ f) (a : Q.quad f = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ {N C n : ℕ}, N ≤ C → 0 < n →
      ∀ {R : Cell → ℚ}, accepts Q q D N C n R → kills N C n R := by
  obtain ⟨D,v,e⟩ := independence (f:=f) (fun i => ⟨_,u i⟩) h
  refine ⟨D,v,?_⟩
  intro N C n b z R m
  cases m with
  | moment y j x w => exact moment_row _ y j x w
  | ratio w k t j x d =>
    obtain ⟨l,g⟩ := substitute j p a
    exact trace_row w k b z u t l g x d
  | residue k t j x w d =>
    obtain ⟨l,g⟩ := substitute j p a
    exact split_row (NeZero.pos _) k b z u t l g x d (e (NeZero.pos _) w)

open Matrix

def passes (Q : Shape ρ) (q : ρ → ℚ) (D : ℕ) : Prop :=
  ∀ {N C n : ℕ}, 0 < N → N ≤ C → 0 < n →
    ∀ {κ : Type} [Fintype κ] (F : κ → Cell → ℚ), (∀ j, accepts Q q D N C n (F j)) →
      fits N C n F ∧
      ∃ c : Grid (side N C n) → ℤ, admissible (cells _) (side N C n) (unitSide C n) C n c ∧
        (columns (cells (side N C n)) F) *ᵥ (fun i => (c i:ℚ)) = 0

theorem checks (u : ∀ i, exp (f i) = q i)
    (p : ∀ i, 0 < f i) (h : LinearIndependent ℚ f) (a : Q.quad f = 0) :
    ∃ D : ℕ, 0 < D ∧ passes Q q D := by
  obtain ⟨D,v,s⟩ := simultaneous u p h a
  refine ⟨D,v,?_⟩
  intro N C n k b z κ _ F e
  have j : ∀ i, kills N C n (F i) := fun i => s b z (e i)
  exact ⟨fits_of_kills k b z j,witnesses k b z j⟩

end Sheets
end Kummer
end FeedbackProof
end
