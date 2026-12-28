module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.ComparisonSpec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Cover.RET
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Localization.Defs
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.Sheets
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.RCost.DetCost
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Taylor.Transfer
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Connectivity
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Cover.Existence
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Cover.Perfect
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Localization.Packet
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Localization.Trace
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.Affine
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.Riemann
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Perfect
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.RCost.Height
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Taylor.TransferProof
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Taylor.WindowProof

/-! # Curve Period Foundations -/

public section

theorem OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.Clopen :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCover :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCover.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.PerfectCover :=
  @OAI.NumberTheory.Transcendence.Curves.PerfectCover.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Perfect.assembled :
    OAI.NumberTheory.Transcendence.Curves.Perfect :=
  @OAI.NumberTheory.Transcendence.Curves.Perfect.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
  @OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled :
    OAI.NumberTheory.Transcendence.Curves.ProGalois :=
  @OAI.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled)
