module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Exponential/Numerical/OverLog.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Shared.Logs

/-! Exponential independence over logarithms. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential

def ExpOverLog : Prop :=
  ∀ β : qbar, β ≠ 0 → Transcendental logField (Complex.exp β)

end OAI.NumberTheory.Transcendence.Exponential
