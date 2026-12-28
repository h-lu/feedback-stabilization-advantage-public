module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
Selected proof branch only.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Braid.Spec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Displacement.Cancel
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Displacement.Character
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Headline
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Kummer.Spec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.LogScaled
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Probe.Global
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Probe.Spec
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Readout.Defs
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Braid.Obstruction
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Displacement.Path
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Instructions.Obstruction
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Kummer.Numerical
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Kummer.PathSystem
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Lift.Close
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Numerical.Descend
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Probe.Primes
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Readout.Final
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Proofs.LogarithmIndependence
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer

/-! # Exponential And Logarithm Independence -/

public section

theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Windows :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Supply :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid :=
  @OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox :=
  @OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
    (@OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn :=
  @OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift :=
  @OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAI.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAI.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»})
