module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Lefschetz/HB.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Lefschetz.An
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.Betti.Scalar

/-! # Betti cohomology of a cell

Abbreviations for Betti cohomology of a cell of schemes at a complex point.
For module instances, also import the scalar-action API on Cell.
-/
@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

variable {S : Scheme.{0}}

/-- Betti cochains of a cell. -/
abbrev CB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] : Cx.{0} :=
  X.CS (SFT.anFunctor s) A

/-- Betti cohomology of a cell. -/
abbrev HB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{0} :=
  X.HS (SFT.anFunctor s) A i

end OAI.NumberTheory.Transcendence.Cell
