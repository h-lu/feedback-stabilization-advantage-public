module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Exponential/LogScaled.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Shared.Logs
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Arith.Scale.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Independence with moving coefficients for logarithms, exponentials. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith

def LogAIScaled.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    ∀ σ : Scale, AlgebraicIndependent σ.S (σ.ι ∘ ℓ)

def ExpOverLogScaled : Prop :=
  ∀ β : qbar, β ≠ 0 → ∀ σ : Scale,
    Transcendental ↥(σ.S ⊔ logField.map σ.ι) (σ.ι (Complex.exp β))

end OAI.NumberTheory.Transcendence.Exponential
