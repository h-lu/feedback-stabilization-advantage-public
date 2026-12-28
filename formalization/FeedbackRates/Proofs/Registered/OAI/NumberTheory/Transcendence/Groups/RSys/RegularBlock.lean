module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Groups/RSys/RegularBlock.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Groups.Affine.Regular

/-! Block diagonal is regular. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {ι : Type} [DecidableEq ι]

@[fun_prop]
theorem Regular.matrix_blockDiagonal' {d e : ι → Type} {X : Type} [Preaffine X]
    {A : ∀ i, X → Matrix (d i) (e i) ℂ} (h : ∀ i, Regular (A i)) :
    Regular (fun x => blockDiagonal' fun i => A i x) := by
  apply regular_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases eq_or_ne i j with rfl | hne
  · simp only [blockDiagonal'_apply_eq]
    exact (h _).matrix_apply ..
  · simp_rw [blockDiagonal'_apply_ne _ _ _ hne]
    exact regular_const

variable {d : ι → Type} [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]

@[fun_prop]
theorem regular_glBlock :
    Regular (glBlock (d := d) (R := ℂ)) := by
  apply regular_units_iff.mpr
  simp only [glBlock_val, glBlock_inv_val]
  exact ⟨.matrix_blockDiagonal' fun i => (regular_apply i).units_val,
    .matrix_blockDiagonal' fun i => (regular_apply i).inv.units_val⟩

end OAI.NumberTheory.Transcendence.Groups
