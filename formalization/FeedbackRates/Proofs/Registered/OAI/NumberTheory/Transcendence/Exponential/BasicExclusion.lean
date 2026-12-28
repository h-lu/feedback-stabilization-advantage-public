module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Exponential/BasicExclusion.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Arith.Scale.Defs
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! Binomial exclusion needed for exponential–Tate independence. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith

def BasicExclusion : Prop :=
  ∀ (σ : Scale) (β : qbar), β ≠ 0 → ∀ m : ℤ,
    Transcendental σ.S (σ.ι (Complex.exp β / tatePeriod ^ m))

end OAI.NumberTheory.Transcendence.Exponential
