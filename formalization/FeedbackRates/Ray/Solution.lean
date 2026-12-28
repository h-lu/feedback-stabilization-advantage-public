module

public import FeedbackRates.Ray.Statement
public import FeedbackRates.Proofs.PlaneCost
public import FeedbackRates.Proofs.Repair
public import FeedbackRates.Proofs.Penalty
public import FeedbackRates.Proofs.Threshold
public import FeedbackRates.Proofs.Sharp
public import FeedbackRates.Proofs.Metric
public import FeedbackRates.Proofs.RotationAlgorithm

/-!
# Feedback rates · Ray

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

/-- Theorem 5.1. The same normalized family is used in both cost functions. -/
theorem costCriterion :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ((∃ c, F (scale B c) < L (scale B c)) ↔ F B < 1) ∧
    ∀ c : Fin m → ℝ,
      IsGreatest (Kdir B c '' {x | eucl x = 1}) (K B c) ∧
      (F (scale B c) < L (scale B c) ↔ K B c < H B c) ∧
      (F (scale B c) < L (scale B c) →
        K B c = ↑(Real.log (F (scale B c))) ∧ H B c = ↑(Real.log (L (scale B c)))) := by
  exact FeedbackProof.prove_costCriterion

/-- (5.3). Any finite cover of the given quality gives this penalty bound. -/
theorem penalty :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (k : ℕ) (δ : ℝ), 0 ≤ δ → δ < 1 →
    (∀ x, eucl x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ k ∧
      eucl ((prod B w).mulVec x) ≤ δ) →
    ∀ (c : Fin m → ℝ) (D : ℝ), (∀ i, 4 * k / (1 - δ) * |c i| ≤ D) →
      H B c = sInf {u : EReal | ∃ w : Word m, w ≠ [] ∧
        u = ↑((cost c w + D * distortion B w) / w.length)} := by
  exact FeedbackProof.prove_penalty

/-- Theorem C, interval and §5.2 transition formula. Positive infinity is allowed.
A finite endpoint always has equality. The two tests use one and the same word. -/
theorem transition :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B → ∀ c : Fin m → ℝ,
    (∀ t : ℝ, 0 < F (ray B c t) ∧ 0 < L (ray B c t) ∧
      (0 < gap B c t ↔ F (ray B c t) < L (ray B c t))) ∧
    (1 ≤ F B → ∀ t : ℝ, F (ray B c t) = L (ray B c t)) ∧
    (F B < 1 → ∃ (h : ℝ) (T : EReal), H B c = ↑h ∧ 0 < T ∧
      IsLeast (tau B c h '' {x | eucl x = 1}) T ∧
      (∀ t : ℝ, 0 ≤ t → H B (fun i => t * c i) = ↑(t*h)) ∧
      ∀ t : ℝ, 0 ≤ t →
        (0 < gap B c t ↔ (t : EReal) < T) ∧
        (T ≤ (t : EReal) → F (ray B c t) = L (ray B c t)) ∧
        (0 < gap B c t ↔ ∀ x, eucl x = 1 → ∃ w : Word m,
          w ≠ [] ∧ directional B x w < 0 ∧
          directional B x w + t * (cost c w - (w.length : ℝ) * h) < 0)) := by
  exact FeedbackProof.prove_transition

/-- Theorem C. The coefficient includes the cases s = 0 and s = t. -/
theorem rayBound :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (c : Fin m → ℝ) (s t : ℝ), 0 ≤ s → s ≤ t → 0 < t → 0 < gap B c t →
      ell B c s = s / t * ell B c t ∧
      (1 + s / t) / 2 * gap B c t ≤ gap B c s := by
  exact FeedbackProof.prove_rayBound

/-- Theorem C, sharpness for every ratio and mode count. (9.7) even gives integer data
at the positive end. Rescaling c allows any specified t, with no rationality imposed at s. -/
theorem raySharp :
  ∀ m : ℕ, 2 ≤ m → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ (B : Family m 2) (c : Fin m → ℝ), unimod B ∧ Function.Injective B ∧
      Function.Injective (ray B c t) ∧ rational (ray B c t) ∧ integral (ray B c t) ∧
      0 < gap B c t ∧ gap B c (u * t) < ((1 + u) / 2 + ε) * gap B c t := by
  exact FeedbackProof.prove_raySharp

/-- §5.2. Product comparison along the full line of costs. -/
theorem rayContinuity :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (c : Fin m → ℝ) (s t : ℝ),
      let C := sSup (Set.range fun i => |c i|)
      |ell B c s - ell B c t| ≤ C * |s - t| ∧
      |Real.log (F (ray B c s)) - Real.log (F (ray B c t))| ≤ C * |s - t| := by
  exact FeedbackProof.prove_rayContinuity

/-- §5.2. Irrational rotation as the cheaper normalized letter, in any such metric. -/
theorem rotationThreshold :
  ∀ (B : Family 2 2) (G : Mat 2), unimod B → infiniteRotation G (B 0) →
    ∀ u : ℝ, 0 ≤ u →
      let A := duo (B 0) (Real.exp u • B 1)
      L A = 1 ∧ (F A < L A ↔ u < Real.log (op (metricNorm G) (B 1))) := by
  exact FeedbackProof.prove_rotationThreshold

/-- §5.2. Rational recognition, explicit metric, computation of the threshold and exact decision. -/
theorem rotationAlgorithm :
  (∀ A : Family 2 2, rational A → regular A → 0 < (A 0).det →
    (traceTest (A 0) ↔ ∃ G, infiniteRotation G (normal A 0)) ∧
    (traceTest (A 0) → infiniteRotation (ellipticMetric (A 0)) (normal A 0))) ∧
  let D := fun z => invPair z ∧ traceTest (plane z 0) ∧ costs (plane z) 0 ≤ costs (plane z) 1
  decides D planeStrict ∧ approximable D
    (fun z => Real.log (op (metricNorm (ellipticMetric (plane z 0))) (normal (plane z) 1))) := by
  exact FeedbackProof.prove_rotationAlgorithm

end Feedback
end
