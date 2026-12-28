module

public import Statement
public import FeedbackRates.Proofs.Policy
public import FeedbackRates.Proofs.Cone

/-!
# Feedback rates · Rates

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

/-- §1 (1.1)–(1.2), §2. Both infima have nonempty domains in every norm.
The common-signal rate is unchanged if its constant may depend on the state. -/
theorem rates :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (commonRates A N).Nonempty ∧ (∀ x, (pointRates A N x).Nonempty) ∧
    IsGLB (commonRates A N) (L A) ∧
    IsGLB {r | 0 < r ∧ ∃ σ, ∀ x, ∃ C > 0, boundedAt A N r C σ x} (L A) ∧
    IsLUB {v | ∃ x : Vec d, x ≠ 0 ∧ v = sInf (pointRates A N x)} (F A) ∧
    0 ≤ F A ∧ F A ≤ L A := by
  exact FeedbackProof.prove_rates

/-- §1–2. The norm and finite extrema in the formulas really exist.
The operator supremum also gives the maximum after taking any positive length root. -/
theorem extrema :
  ∀ (m d : ℕ), 0 < m → 0 < d → IsNorm (eucl (d := d)) ∧
    ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
      (∀ P : Mat d, IsGreatest {v | ∃ x, N x = 1 ∧ v = N (P.mulVec x)} (op N P)) ∧
      (∀ w : Word m, w ≠ [] →
        IsGreatest {v | ∃ x, N x = 1 ∧ v = root w.length (N ((prod A w).mulVec x))}
          (root w.length (op N (prod A w)))) ∧
      ∀ n : ℕ,
        IsLeast {v | ∃ w : Word m, w.length = n ∧ v = op N (prod A w)} (minOp A N n) ∧
        (∀ x : Vec d, ∃ v, IsLeast
          {a | ∃ w : Word m, w.length = n ∧ a = N ((prod A w).mulVec x)} v) ∧
        IsGreatest {v | ∃ x, N x = 1 ∧ IsLeast
          {a | ∃ w : Word m, w.length = n ∧ a = N ((prod A w).mulVec x)} v} (ballRadius A N n) := by
  exact FeedbackProof.prove_extrema

/-- (1.1), (2.1)–(2.3). Limits, both orders of optimization and spectral radii. -/
theorem wordFormulas :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    Tendsto (fun n => root n (minOp A N n)) atTop (𝓝 (L A)) ∧
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (op N (prod A w))} (L A) ∧
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (rho (prod A w))} (L A) ∧
    IsGreatest {r | ∃ x, N x = 1 ∧ r = sInf {u | ∃ w : Word m, w ≠ [] ∧
      u = root w.length (N ((prod A w).mulVec x))}} (F A) ∧
    Tendsto (fun n => root n (ballRadius A N n)) atTop (𝓝 (F A)) ∧
    IsGLB {r | ∃ n > 0, r = root n (ballRadius A N n)} (F A) := by
  exact FeedbackProof.prove_wordFormulas

/-- Lemma 2.1. A strict test, finite subcover and uniform control at all times. -/
theorem finiteCover :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    ∀ r : ℝ, 0 < r →
      (F A < r ↔ ∀ x, N x = 1 → ∃ w : Word m, w ≠ [] ∧
        N ((prod A w).mulVec x) < r ^ w.length) ∧
      (F A < r ↔ ∃ W : Finset (Word m), (∀ w ∈ W, w ≠ []) ∧
        ∀ x, N x = 1 → ∃ w ∈ W, N ((prod A w).mulVec x) < r ^ w.length) ∧
      (F A < r ↔ ∃ n ≥ 1, covers A N r n) ∧
      (F A < r → ∃ s ∈ Ioo 0 r, ∃ C > 0, ∀ x, ∃ σ, boundedAt A N s C σ x) := by
  exact FeedbackProof.prove_finiteCover

/-- Theorem A, geometric part. One direction works for every nonempty word. -/
theorem equalityWitness :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (F A = L A ↔ ∃ x, missed A N (L A) x) ∧
    (L A = 0 → F A = 0 ∧ ∀ x, N x = 1 → missed A N (L A) x) := by
  exact FeedbackProof.prove_equalityWitness

/-- §2. Pointwise and common convergence for every positive scaling. -/
theorem scaledConvergence :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    ∀ r : ℝ, 0 < r → (F A < r ↔ ∀ x, ∃ σ, decays A N r σ x) ∧
      (L A < r ↔ ∃ σ, ∀ x, decays A N r σ x) := by
  exact FeedbackProof.prove_scaledConvergence

/-- §2. Common scaling for comparison, including systems with a zero rate. -/
theorem commonScale :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (∀ s : ℝ, 0 < s → F (s • A) = s * F A ∧ L (s • A) = s * L A) ∧
    (F A < L A ↔ ∃ r > 0, (∀ x, ∃ σ, decays A N r σ x) ∧
      ¬ ∃ σ, ∀ x, decays A N r σ x) := by
  exact FeedbackProof.prove_commonScale

/-- §2. Upper semicontinuity in an indexed tuple and Borel stationary feedback. -/
theorem stationary :
  ∀ (m d : ℕ), 0 < m → 0 < d → UpperSemicontinuous (F (m := m) (d := d)) ∧
    ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N → ∀ r > F A,
      ∃ π : Vec d → Fin m, Measurable π ∧
        (∀ (c : ℝ), c ≠ 0 → ∀ x, x ≠ 0 → π (c • x) = π x) ∧
        ∃ C > 0, ∀ x n, N (closedLoop A π x n) ≤ C * r ^ n * N x := by
  exact FeedbackProof.prove_stationary

/-- §1, §6–8. Simultaneous similarity, signs and relabelling.
Any indexing with the same image gives the same two rates. -/
theorem coordinates :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (∀ (B : Family m d) (P : Mat d), P.det ≠ 0 → (∀ i, P * A i = B i * P) →
      F A = F B ∧ L A = L B) ∧
    (∀ s : Fin m → ℝ, (∀ i, |s i| = 1) → F (fun i => s i • A i) = F A ∧
      L (fun i => s i • A i) = L A) ∧
    (∀ (k : ℕ) (B : Family k d), Set.range A = Set.range B → F A = F B ∧ L A = L B) := by
  exact FeedbackProof.prove_coordinates

/-- §2.1. Invariance away from zero, rank one in the closure and zero products. -/
theorem invariant :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (0 < L A →
      (F A = L A ↔ ∃ S : Set (Vec d), S.Nonempty ∧ IsClosed S ∧
        (∃ c > 0, ∀ x ∈ S, c ≤ eucl x) ∧
        ∀ i x, x ∈ S → (L A)⁻¹ • (A i).mulVec x ∈ S) ∧
      (∀ P ∈ closure {M | ∃ w : Word m, M = (L A ^ w.length)⁻¹ • prod A w},
        Matrix.rank P = 1 → F A = L A)) ∧
    ((∃ w : Word m, w ≠ [] ∧ Matrix.rank (prod A w) = 1) → F A = L A) ∧
    ((∃ w : Word m, w ≠ [] ∧ prod A w = 0) → F A = 0 ∧ L A = 0) := by
  exact FeedbackProof.prove_invariant

/-- §2.1. A common invariant proper cone suffices, including the positive orthant. -/
theorem cone :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (∀ K : Set (Vec d), IsClosed K → Convex ℝ K → (interior K).Nonempty →
      (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) →
      (∀ x ∈ K, -x ∈ K → x = 0) → (∀ i x, x ∈ K → (A i).mulVec x ∈ K) →
      F A = L A) ∧ ((∀ i j l, 0 ≤ A i j l) → F A = L A) := by
  exact FeedbackProof.prove_cone

end Feedback
end
