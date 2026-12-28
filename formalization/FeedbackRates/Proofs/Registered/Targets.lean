module
/-
Adam Henriksson, CC BY 4.0. Strong exponential tests and single-valued polylogarithms, v5.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
Targets.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
Selected proof branch only.
-/

public import FeedbackRates.Proofs.Registered.SharpShifts.Algebraic
import FeedbackRates.Proofs.Registered.License
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

@[expose] public noncomputable section
namespace SharpShiftTests

/-- Ordinary four exponentials by specializing the shifts to zero. -/
theorem ordinary_four_exponentials {x y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j)) := by
  by_contra! h
  have he (i j : Fin 2) : IsAlgebraic ℚ (Complex.exp (x i * y j)) :=
    Classical.byContradiction (h i j)
  have ht := SharpShifts.sharp_algebraic_of
    OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled hx hy 0 (fun _ _ => isAlgebraic_zero) (by simpa using he)
  exact (mul_ne_zero (hx.ne_zero 0) (hy.ne_zero 0)) (ht 0 0)

end SharpShiftTests
