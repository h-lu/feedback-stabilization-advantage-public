module

public import FeedbackRates.Blocks.Statement
public import FeedbackRates.Proofs.Scalar
public import FeedbackRates.Proofs.Dual
public import FeedbackRates.Proofs.ZeroColumns
public import FeedbackRates.Proofs.BalanceInterval
public import FeedbackRates.Proofs.SplitTest
public import FeedbackRates.Proofs.SplitExample

/-!
# Feedback rates · Blocks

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

/-- Theorem 6.1. Arbitrary main matrices, all finite numbers of positive scalar blocks,
attainment for each radius, including a main block of rate zero. -/
theorem blockDual :
  ∀ (m d k : ℕ), 0 < m → 0 < d → 0 < k →
    ∀ (A : Family m d) (r : Fin m → Fin k → ℝ), (∀ i j, 0 < r i j) →
      ∀ feedback : Bool, IsGreatest (objective feedback A r '' simplex k)
        (logRate (radius feedback (extend A r))) := by
  exact FeedbackProof.prove_blockDual

/-- §6.1, (6.1′). Signs are irrelevant, a column containing a zero may be dropped,
and adjoining a common positive scalar takes the maximum. -/
theorem scalarRules :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (feedback : Bool),
    (∀ (k : ℕ) (r : Fin m → Fin k → ℝ),
      radius feedback (extend A r) = radius feedback (extend A (fun i j => |r i j|))) ∧
    (∀ (r : Fin m → ℝ), (∃ i, r i = 0) →
      radius feedback (extend A (fun i (_ : Fin 1) => r i)) = radius feedback A) ∧
    ∀ s : ℝ, 0 < s →
      radius feedback (extend A (fun _ (_ : Fin 1) => s)) = max (radius feedback A) s := by
  exact FeedbackProof.prove_scalarRules

/-- §6.1. Equality for every positive reweighting passes to every such extension. -/
theorem scalarEquality :
  ∀ (m d k : ℕ), 0 < m → 0 < d → 0 < k →
    ∀ (A : Family m d) (r : Fin m → Fin k → ℝ), (∀ i j, 0 < r i j) →
    (∀ c, F (scale A c) = L (scale A c)) → F (extend A r) = L (extend A r) := by
  exact FeedbackProof.prove_scalarEquality

/-- §6.1. A singular planar mode forces equality with any number of scalar coordinates. -/
theorem singularBlocks :
  ∀ (m k : ℕ), 0 < m → ∀ (A : Family m 2) (r : Fin m → Fin k → ℝ),
    ¬ regular A → F (extend A r) = L (extend A r) := by
  exact FeedbackProof.prove_singularBlocks

/-- §6.2, (6.2a). A single pair of endpoints works for every choice of costs. -/
theorem endpointInterval :
  ∀ B : Family 2 2, unimod B → F B < 1 →
    ∃ lo hi, endpoints B lo hi ∧ ∀ c, H B c = ↑(min (avg c lo) (avg c hi)) := by
  exact FeedbackProof.prove_endpointInterval

/-- Theorem 6.2. The face test is strict and the extra vertex test uses the original pair. -/
theorem splitTest :
  ∀ k : ℕ, 0 < k → ∀ (A : Family 2 2) (r : Fin 2 → Fin k → ℝ),
    regular A → (∀ i j, 0 < r i j) →
    let B := normal A
    let D := extend A r
    (1 ≤ F B → F D = L D) ∧
    (F B < 1 → ∃ lo hi V V₀ : ℝ, endpoints B lo hi ∧
      let T := envelope A r lo hi
      IsGreatest (T '' simplex k) V ∧ IsGreatest (T '' face k) V₀ ∧
      (F D < L D ↔ V₀ < V ∧ (T (vertex k) < V ∨ F A < L A)) ∧
      (F D < L D → Real.log (L D) = V)) := by
  exact FeedbackProof.prove_splitTest

/-- Example 6.3 and Figure 1. The actual envelope on the full simplex, its
maximizing plane weight, all three plotted peaks, and the two rate regimes. -/
theorem splitExample :
  let B := duo !![4/5, -3/5; 3/5, 4/5] !![0, -2; 1/2, 0]
  let A := duo (B 0) ((4 : ℝ) • B 1)
  let r (z : ℝ) (i : Fin 2) (_ : Fin 1) := if i = 0 then 4 else (4 : ℝ) ^ z
  let weight (t : ℝ) : Weight 1 := (t, fun _ => 1 - t)
  let height (z : ℝ) (θ : Weight 1) := envelope A (r z) 0 1 θ / Real.log 4
  let peak (z t h : ℝ) :=
    weight t ∈ simplex 1 ∧ height z (weight t) = h ∧
      IsGreatest (height z '' simplex 1) h ∧
      ∀ θ ∈ simplex 1, height z θ = h → θ = weight t
  (∀ i x, eucl x ≤ eucl ((A i).mulVec x)) ∧
  (A 0).transpose * A 0 = 1 ∧ (B 0).det = 1 ∧
  (B 0).trace = 8/5 ∧ ¬ IsIntegral ℤ (B 0).trace ∧
  (∀ n : ℕ, 0 < n → B 0 ^ n ≠ 1) ∧
  (∀ x, eucl x = 1 → ∃ n : ℕ, eucl ((B 1).mulVec ((B 0 ^ n).mulVec x)) < 1) ∧
  B 1 ^ 2 = -1 ∧
  (∃ C : ℝ, 0 < C ∧ ∀ i (n : ℕ) x, eucl ((B i ^ n).mulVec x) ≤ C * eucl x) ∧
  normal A = B ∧ unimod B ∧ F A = 1 ∧ L A = 1 ∧ F B < 1 ∧ endpoints B 0 1 ∧
  peak 0 (1/2) (1/2) ∧ peak (1/2) (1/3) (2/3) ∧ peak 1 0 1 ∧
  ∀ z : ℝ, 0 ≤ z →
    let D := extend A (r z)
    (∀ t ∈ Icc (0 : ℝ) 1, weight t ∈ simplex 1 ∧
      height z (weight t) = min (1 - t) (t + z * (1 - t))) ∧
    (z < 1 → peak z ((1 - z) / (2 - z)) (1 / (2 - z)) ∧
      F D < L D ∧ L D = (4 : ℝ) ^ (1 / (2 - z))) ∧
    (1 ≤ z → peak z 0 1 ∧ F D = 4 ∧ L D = 4) := by
  exact FeedbackProof.prove_splitExample

end Feedback
end
