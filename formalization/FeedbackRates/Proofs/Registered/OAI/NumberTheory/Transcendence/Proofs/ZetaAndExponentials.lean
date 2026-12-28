module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Drive.Operations
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Drive.Closure
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Drive.Path
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

/-! # Zeta And Exponentials -/

public section

theorem OAI.NumberTheory.Transcendence.Drive.Closure.assembled :
    OAI.NumberTheory.Transcendence.Drive.Closure :=
  @OAI.NumberTheory.Transcendence.Drive.assemblyStepClosure

theorem OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.CoverReadyQual :=
  @OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)
