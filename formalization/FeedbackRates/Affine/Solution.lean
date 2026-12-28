module

public import Statement
public import FeedbackRates.Proofs.Growth
public import FeedbackRates.Proofs.Adjustment
public import FeedbackRates.Proofs.LiftUpper
public import FeedbackRates.Proofs.LiftLimits

/-!
# Feedback rates · Affine

Haibo Lu, *When does state feedback improve the rate of a linear switched system?*
Proofs for the frozen R3 statements.
Generated from Statement.lean. Original Lean source licensed under Apache-2.0.
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace Feedback
variable {m d k : ℕ}

/-- Proposition 9.1 and Lemma 9.2. One overhead works for both estimates at every p.
The constant in the order bound depends only on m. -/
theorem affineReturns :
  ∀ m : ℕ, 2 ≤ m → ∃ (C : ℝ) (K₀ : ℕ), 0 < C ∧ ∀ K ≥ K₀, admissibleK m K →
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ C * Real.log (Real.log K) / Real.log K ∧ steering m K u ∧
      ∀ p ∈ Icc (0 : ℝ) 1,
        let b := (m : ℝ) / K
        let A := lifts m K p
        L A = 1 ∧ max (b ^ p) ((m : ℝ) ^ (p-1)) ≤ F A ∧
          F A ≤ max (b ^ p) ((m : ℝ) ^ (-(1-p)/(1+u))) := by
  exact FeedbackProof.prove_affineReturns

/-- (9.6) and sharpness in Theorem C. The same sequence has the full gap profile. -/
theorem affineLimits :
  ∀ m : ℕ, 2 ≤ m →
    alongK m (fun K => F (lifts m K (Real.log m / Real.log K))) (1 / m) ∧
    alongK m (fun K => F (lifts m K (1/2))) (1 / Real.sqrt m) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, alongK m
      (fun K => let A := lifts m K ((1-s)/2 + s*(Real.log m / Real.log K))
                Real.log (L A / F A)) ((1+s) / 2 * Real.log m) := by
  exact FeedbackProof.prove_affineLimits

/-- §1, §9, Appendix A. Fixed maps and separation constant before the length
quantifier, for every positive exponent loss. -/
theorem preimageGrowth :
  ∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ →
    ∃ (K : ℕ) (c : ℝ), admissibleK m K ∧ 0 < c ∧
      ∀ N : ℕ, ∃ n > N, ∃ X : Finset ℝ, (m : ℝ)^((1-δ)*n) ≤ (X.card : ℝ) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → c * ((m : ℝ)^n)⁻¹ ≤ |x-y|) ∧
        ∀ x ∈ X, ∃ w : Word m, w.length = n ∧ ∀ t, act K w t = (m : ℝ)^n * (t-x) := by
  exact FeedbackProof.prove_preimageGrowth

/-- Lemma A.2. The dilation uses S^(2v) after T^u. The translation and length
bounds have one constant independent of the target and scale. -/
theorem adjustment :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K →
    let a := (m : ℝ) * K
    let b := (m : ℝ) / K
    (∀ D ε : ℝ, 1 < D → 0 < ε → ∃ C > (0 : ℝ), ∀ H₀ σ z : ℝ, 1 ≤ H₀ →
      σ ∈ Icc (1 / (D*H₀)) (D/H₀) → z ∈ Icc (1/D) D →
        ∃ u v : ℕ, |σ * b^(2*v) * a^u - z| < ε ∧
          |σ * b^(2*v) * (a^u - 1) / (a-1)| ≤ C ∧ (u : ℝ) + 2*v ≤ Real.log H₀ / Real.log a + C) ∧
    (∀ D ε : ℝ, 0 < D → 0 < ε → ∃ C : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∀ z ∈ Icc (-D) D, ∃ w : Word m, (∀ i ∈ w, i.val < 2) ∧ w.length ≤ C ∧ |act K w t - z| < ε) := by
  exact FeedbackProof.prove_adjustment

end Feedback
end
