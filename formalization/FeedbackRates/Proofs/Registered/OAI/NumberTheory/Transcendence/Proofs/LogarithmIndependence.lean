module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Proofs/LogarithmIndependence.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
Selected proof branch only.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.Affine
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Shrink
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity

/-! # Logarithm Independence -/

public section

theorem OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCurve :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)
