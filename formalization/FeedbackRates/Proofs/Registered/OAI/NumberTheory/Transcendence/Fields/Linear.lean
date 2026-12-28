module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Fields/Linear.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Fields.Kaehler
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! Linear combinations of algebraically independent numbers. -/

@[expose] public noncomputable section

namespace AlgebraicIndependent

open Set OAI.NumberTheory.Transcendence Fields

variable {F E : Type*} [Field F] [Field E] [CharZero E] [Algebra F E]
    {ι ι' : Type*} {x : ι → E} {y : ι' → E}

/-- Linearly independent linear combinations (also over smaller subfields)
preserve algebraic independence. -/
theorem of_linearIndependent {K : Type*} [Field K] [Algebra K E] [Algebra K F]
    [IsScalarTower K F E]
    (h : AlgebraicIndependent F x) (hli : LinearIndependent K y)
    (hmem : ∀ i, y i ∈ Submodule.span K (range x)) :
    AlgebraicIndependent F y := by
  rw [FieldDerivation.algebraicIndependent_iff_deriv]
  intro z
  obtain ⟨g,hg⟩ := exists_linearMap hli z
  obtain ⟨d,hd⟩ := exists_derivation h (g ∘ x)
  refine ⟨d,fun i => ?_⟩
  rw [← hg i]
  apply LinearMap.eqOn_span (f := d.toLinearMap.restrictScalars K) _ (hmem i)
  rintro _ ⟨j,rfl⟩
  exact hd j

end AlgebraicIndependent
