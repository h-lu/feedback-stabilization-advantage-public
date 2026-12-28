module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Exponential/Kummer/Spec.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Kummer.Group
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! Path-system application for Kummer periods. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Kummer

/-- Character obstruction on a Kummer group at a Kummer matrix. -/
def Obstruction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ℓ : ι → ℂ),
    (∀ i, Complex.exp (ℓ i) ∈ qbar) →
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) →
    CharObstruction (group ι) (elt tatePeriodUnit ℓ)

end OAI.NumberTheory.Transcendence.Exponential.Kummer
