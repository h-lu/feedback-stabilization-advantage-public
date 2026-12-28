module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Exponential/PathCharacterObstruction.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Groups.Motion.Defs

/-!
# Path character obstruction

A stronger setting for the loop-system theorem of paper 4.
We need tensor generation from path systems, and only motion
(not bounded index or residual independence).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential

open Matrix Groups Curves

/-- Comparison is generic in its torsor; only characters can explain
exponential dependencies. Both statements for all scales. -/
def PathCharacterObstruction : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar (↥S × ↥(GK K)) ι),
    PathGenerated X → Sᶜ.Finite →
    ∀ G : Subgroup (GL ι ℂ), Motion G S X.T →
      ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
      DefinedOver qbar (G : Set (GL ι ℂ)) →
      TorsorCharObstruction G X.P

end OAI.NumberTheory.Transcendence.Exponential
