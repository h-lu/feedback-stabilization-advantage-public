module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Curves/Paths/VanishSpec.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.An.SolAff
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-! # Vanishing of higher Betti cohomology of smooth affine curves (target) -/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Curves

open Betti Cell

class CurveVanish : Prop where
  cohom {k : Type} [Field k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (R : Type) [AddCommGroup R] {i : ℤ} (hi : 1 < i) :
    Subsingleton (Betti.cohom R (Sol s A) i)

namespace CurveVanish

variable [CurveVanish] {k : Type} [Field k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (R : Type)

lemma aff [AddCommGroup R] {i : ℤ} (hi : 1 < i) :
    Subsingleton (Betti.cohom R ((SFT.aff k A).pt (Sp.pt s)) i) := by
  let := cohom s A R hi
  exact (Betti.pull_qiso_equiv (A := R) (Sol.affPtHomeo s A).toHomotopyEquiv i).1.subsingleton

lemma single [Ring R] {i : ℤ} (hi : 1 < i) :
    Subsingleton ((Cell.single (SFT.aff k A)).HB (Sp.pt s) R i) :=
  letI := aff s A R hi
  (singleB ..).injective.subsingleton

end CurveVanish
end OAI.NumberTheory.Transcendence.Curves
