module

public import FeedbackRates.Covering.Statement
public import FeedbackRates.Proofs.Exceptional
public import FeedbackRates.Proofs.Interval

/-!
# Feedback rates · Covering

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

/-- Lemma A.1 and Appendix B. Both constants are uniform in X, Y and R. -/
theorem intervalNet :
  ∀ M γ : ℝ, 2 ≤ M → 0 < γ → γ ≤ 1/2 →
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ X Y : Set ℝ,
      separatedX X M γ R → massY Y M γ R →
        MeasurableSet (goodNet X Y M γ R) ∧
        ENNReal.ofReal (1 - C * R ^ (-delta γ / 2)) ≤ MeasureTheory.volume (goodNet X Y M γ R) := by
  exact FeedbackProof.prove_intervalNet

/-- Lemma A.3. The lower bound includes the full separation K^(-h)/R. -/
theorem manyPreimages :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    (∃ h, blockSize m K h) ∧
    ∀ h, blockSize m K h → ∀ n : ℕ, 0 < n → h ∣ n →
      let X := preimages m K h n
      let R := (m : ℝ)^n
      separatedX X ((K : ℝ)^h) (exponent m K) R ∧
      ∀ x ∈ X, ∃ w : Word m, w.length = n ∧ ∀ t, act K w t = R * (t-x) := by
  exact FeedbackProof.prove_manyPreimages

/-- Lemma A.4. The same constant works for every level of every return.
The Y choices can be realized independently by words of the stated length. -/
theorem levelSets :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    ∀ h, blockSize m K h → ∃ (M : ℝ) (n₀ : ℕ), 2 ≤ M ∧
    ∀ n ≥ n₀, h ∣ n →
      let R := (m : ℝ)^n
      let q := contraction m K
      separatedX (preimages m K h n) M (exponent m K) R ∧
      (∀ j, massY (digitsAt m K R j) M (exponent m K) R) ∧
      ∀ (N : ℕ) (y : Fin N → ℝ), (∀ j, y j ∈ digitsAt m K R j.val) →
        ∃ w : Word m, w.length = 5 * depth q R N ∧
          ∀ t, act K w t = q^(depth q R N) * t + ∑ j, (R^j.val)⁻¹ * y j := by
  exact FeedbackProof.prove_levelSets

/-- Lemma A.5. The dilation and the digit sets are fixed before the choices.
The exceptional levels can be an arbitrary subset. -/
theorem exceptionalLevels :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    ∃ C R₀ : ℝ, 1 ≤ C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ (N : ℕ) (E : Finset (Fin N)),
      ∃ (s : ℝ) (Z : Fin N → Set ℝ), 1 ≤ R^N * s ∧ R^N * s ≤ C ∧
        (∀ j, Z j ⊆ Icc (-C) C ∧ (j ∉ E → Z j = {0}) ∧
          (j ∈ E → net (Z j) (eta (exponent m K) R) R)) ∧
        ∀ z : Fin N → ℝ, (∀ j, z j ∈ Z j) →
          ∃ w : Word m, (∀ t, act K w t = s*t + ∑ j, (R^j.val)⁻¹ * z j) ∧
            (w.length : ℝ) ≤ N * (Real.log R / Real.log ((K : ℝ)/m) + C) + C * E.card * Real.log R := by
  exact FeedbackProof.prove_exceptionalLevels

end Feedback
end
