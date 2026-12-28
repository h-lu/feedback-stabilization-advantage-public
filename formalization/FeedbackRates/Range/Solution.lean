module

public import Statement
public import FeedbackRates.Proofs.Compression
public import FeedbackRates.Proofs.Endpoints
public import FeedbackRates.Proofs.UnitPlane
public import FeedbackRates.Proofs.Signed
public import FeedbackRates.Proofs.UnitSup
public import FeedbackRates.Proofs.Attainment

/-!
# Feedback rates · Range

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

/-- Proposition 4.1. Projective growth, joint spectral radius and strict estimate. -/
theorem volumeBound :
  ∀ (m d : ℕ), 0 < m → 2 ≤ d → ∀ A : Family m d, 0 < L A →
    ∃ h M : ℝ, Tendsto (fun n => root n (classes A n)) atTop (𝓝 h) ∧
      Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) ∧
      1 ≤ h ∧ h ≤ m ∧ L A ≤ M ∧ L A / h ≤ F A ∧
      (F A < L A →
        let D := max 1 (Real.log (M / L A) / Real.log (L A / F A))
        L A / F A ≤ h ^ (D / (1 + D)) ∧ 1 < h) := by
  exact FeedbackProof.prove_volumeBound

/-- Proposition 4.1. Every asymptotically optimal sequence has the same second root. -/
theorem secondLimit :
  ∀ (m d : ℕ), 0 < m → 2 ≤ d → ∀ A : Family m d, 0 < L A → F A < L A →
    ∀ w : ℕ → Word m, Tendsto (fun j => (w j).length) atTop atTop →
    Tendsto (fun j => root (w j).length (op eucl (prod A (w j)))) atTop (𝓝 (L A)) →
    Tendsto (fun j => root (w j).length (second (prod A (w j)))) atTop (𝓝 (L A)) := by
  exact FeedbackProof.prove_secondLimit

/-- §4. A sequence with a fixed mode count can have varying dimensions. -/
theorem largeAdvantage :
  ∀ m : ℕ, 2 ≤ m →
    (∀ d : ℕ, 2 ≤ d → ∀ (A : Family m d) (M : ℝ), 0 < L A →
      Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) →
      let x := Real.log (L A / F A)
      Real.log m / 2 < x → x ^ 2 / (Real.log m - x) ≤ Real.log (M / L A)) ∧
    (∀ (d : ℕ → ℕ) (A : (j : ℕ) → Family m (d j)) (M : ℕ → ℝ),
      (∀ j, 0 < d j ∧ 0 < L (A j) ∧
        Tendsto (fun n => root n (maxOp (A j) n)) atTop (𝓝 (M j))) →
      Tendsto (fun j => L (A j) / F (A j)) atTop (𝓝 (m : ℝ)) →
      Tendsto (fun j => M j / L (A j)) atTop atTop) := by
  exact FeedbackProof.prove_largeAdvantage

/-- §4. Commuting modes, and the volume bound under invertibility. -/
theorem commutingAndDet :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    ((∀ i j, Commute (A i) (A j)) → F A = L A) ∧
    (regular A → (∑ i, |(A i).det|⁻¹) ^ (-(1 : ℝ) / d) ≤ F A) := by
  exact FeedbackProof.prove_commutingAndDet

/-- Corollary 4.2. Planar determinant modulus one. A singular planar mode gives equality. -/
theorem planarUnit :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2,
    (unimod B → 1 ≤ L B ∧ (F B < L B ↔ F B < 1) ∧
      (F B < L B → L B = 1 ∧ (Real.sqrt m)⁻¹ ≤ F B)) ∧
    (¬ regular B → F B = L B) := by
  exact FeedbackProof.prove_planarUnit

/-- Theorem B. The zero boundaries coincide and the upper endpoint is excluded. -/
theorem strictEndpoint :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (F A = 0 ↔ L A = 0) ∧
    (0 < L A → 0 < F A ∧ 1 ≤ L A / F A ∧ (2 ≤ m → L A / F A < m)) ∧
    (m = 1 ∨ d = 1 → F A = L A) := by
  exact FeedbackProof.prove_strictEndpoint

/-- Theorem B. Every value for exact mode and dimension counts, including degeneracy. -/
theorem range :
  ∀ (m d : ℕ), 0 < m → 0 < d →
    (m = 1 ∨ d = 1 → values m d (fun _ => True) = {1}) ∧
    (2 ≤ m → 2 ≤ d →
      values m d (fun _ => True) = Ico 1 (m : ℝ) ∧
      values m d (fun A => regular A ∧ upper A ∧ L A = 1) = Ico 1 (m : ℝ) ∧
      closure (values m d (fun A => rational A ∧ L A = 1)) = Icc 1 (m : ℝ) ∧
      closure (values m d (fun A => rational A ∧ regular A ∧ upper A ∧ L A = 1)) =
        Icc 1 (m : ℝ)) := by
  exact FeedbackProof.prove_range

/-- Theorem B and §9. Real and rational planar suprema. No attainment is asserted. -/
theorem planarSup :
  ∀ m : ℕ, 2 ≤ m →
    IsLUB (values m 2 unimod) (Real.sqrt m) ∧
    IsLUB (values m 2 (fun A => rational A ∧ unimod A)) (Real.sqrt m) ∧
    IsLUB (values m 2 (fun A => rational A ∧ unimod A ∧ L A = 1)) (Real.sqrt m) := by
  exact FeedbackProof.prove_planarSup

/-- Example 2.2. The full one-parameter family. -/
theorem signedPair :
  ∀ s : ℝ, 1 < s → s ^ 3 ≤ 2 →
    let A := duo !![-s ^ 2, (s ^ 4)⁻¹; 0, (s ^ 4)⁻¹] !![-s⁻¹, 0; 0, s ^ 2]
    L A = 1 ∧ F A = s⁻¹ := by
  exact FeedbackProof.prove_signedPair

end Feedback
end
