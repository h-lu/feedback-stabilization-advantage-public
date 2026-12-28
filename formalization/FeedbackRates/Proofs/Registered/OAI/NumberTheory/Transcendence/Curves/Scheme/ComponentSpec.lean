module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Curves/Scheme/ComponentSpec.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.AffineSol
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Cutting out path components by idempotents -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Curves

class CurveComponents : Prop where
  cut {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ r : A, IsIdempotentElem r ∧ ∀ y : Sol ι A, y r ≠ 0 ↔ Joined x y

end OAI.NumberTheory.Transcendence.Curves
