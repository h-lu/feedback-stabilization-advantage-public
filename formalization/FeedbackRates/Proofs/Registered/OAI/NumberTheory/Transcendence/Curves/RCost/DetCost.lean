module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Curves/RCost/DetCost.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Basic
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Arith.Gauge.Absolute
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.RCost.Split
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Taylor.Basic
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Arith

/-- Absolute jet window height. `n+1 ≤ l` jets of sections of twist n. -/
def jetCost {L : Line qbar} (A : Cover L) (c : qbar) (n l : ℕ) : ℝ :=
  Gauge.cost (P := Emb qbar) (fun v (x : A.W n) => Gauge.sup v (A.jets c l x))

class DetCost : Prop where
  spec (L : Line qbar) (c : qbar) (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ A T : Cover L, A.SplitBy T → T.Regular →
    ∀ n : ℕ, L.d.natDegree + 1 ≤ n → n ≤ 4 * (L.d.natDegree + 1) →
    ∀ l : ℕ, n + 1 ≤ l → l ≤ 4 * (L.d.natDegree + 1) + 2 →
    jetCost A c n l ≤ C * A.deg * Real.log (A.deg + T.deg + 2)

end RCost
end OAI.NumberTheory.Transcendence.Curves
