module

public import FeedbackRates.OrderThree.Statement
public import FeedbackRates.Proofs.ThreeChart
public import FeedbackRates.Proofs.ChartExamples
public import FeedbackRates.Proofs.SeriesArithmetic

/-!
# Feedback rates · OrderThree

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

/-- Theorem 7.7, Steps 1–4. Only the outer crossing can give strict improvement.
The chart exists after the specified reversal and every such chart gives the sign test. -/
theorem threeChart :
  ∀ A : Family 2 3, positiveTri A →
    (F A < L A → critical A 0 2 ∧ ∃ σ : Equiv.Perm (Fin 2), crossing (exterior (A ∘ σ))) ∧
    (crossing (exterior A) →
      let a := A 0 0 0 / A 0 2 2
      let b := A 1 0 0 / A 1 2 2
      let r := A 0 1 1 / A 0 2 2
      let s := A 1 1 1 / A 1 2 2
      (1 ≤ s * r ^ nu a b → F A = L A) ∧
      (s * r ^ nu a b < 1 →
        (∃ a' b' r' s' c d' u v, inChart (oriented A) a' b' r' s' c d' u v) ∧
        ∀ a' b' r' s' c d' u v, inChart (oriented A) a' b' r' s' c d' u v →
          (F A < L A ↔ chartGain a' b' r' s' c d' u v))) := by
  exact FeedbackProof.prove_threeChart

/-- (7.12), Step 5 and Lemma C.1. The interpolated series converges for real data.
For rational data an irrational frequency makes the finite endpoint irrational. -/
theorem seriesArithmetic :
  (∀ a b r s : ℝ, seriesData a b r s → Summable (summand a b r s)) ∧
  (∀ a b r s : ℚ, seriesData a b r s →
    (Irrational (nu a b) → Irrational (star a b r s)) ∧
    (¬ Irrational (nu a b) → ∃ q : ℚ, star a b r s = q) ∧
    (otherEnd a r s = ⊤ ∨ ∃ q : ℚ, otherEnd a r s = ↑(q : ℝ))) := by
  exact FeedbackProof.prove_seriesArithmetic

/-- Example 7.8. A fixed translation in the first family and the unshifted
second chart, the values in (7.12), and both strict intervals for real z. -/
theorem chartExamples :
  (∀ z : ℝ,
    let A := duo !![2,0,0; 0,1/4,1/2; 0,0,1/2] !![1/2,-8,z; 0,1/4,0; 0,0,2]
    let P : Mat 3 := !![1,0,0; 0,1,-2; 0,0,1]
    let y₀ (y : ℝ) := ((A 0).mulVec ![0,y,1]) 1 / A 0 2 2
    let U := chart 4 (1/4) (1/2) (1/8) 0 (-7/4) (-4) (z/2 - 8)
    let D (M : ℝ) := U 1 0 2 + U 1 0 1 * U 1 1 2 * M
    (∀ y, y₀ y = y/2 + 1) ∧ y₀ 2 = 2 ∧
    (∀ t y : ℝ, P.mulVec ![t,y,1] = ![t,y-2,1]) ∧ P.det ≠ 0 ∧
    (∀ i, P * A i = A i 2 2 • (U i * P)) ∧
    inChart A 4 (1/4) (1/2) (1/8) 0 (-7/4) (-4) (z/2 - 8) ∧
    star 4 (1/4) (1/2) (1/8) = 8/15 ∧ otherEnd 4 (1/2) (1/8) = ↑(8/7 : ℝ) ∧
    (∀ M, D M = z/2 - 8 + 7*M) ∧
    (F A < L A ↔ bothSigns (D '' interval 4 (1/4) (1/2) (1/8))) ∧
    (F A < L A ↔ z ∈ Ioo 0 (128/15))) ∧
  let x := star 4 (1/3) (1/3) (1/12) / 3
  Irrational x ∧ x < 4/11 ∧ ∀ z : ℝ,
    let A := duo !![4,0,0; 0,1/3,0; 0,0,1] !![1,-1,z; 0,1/4,1; 0,0,3]
    let U := chart 4 (1/3) (1/3) (1/12) 0 (1/3) (-1/3) (z/3)
    let D (M : ℝ) := U 1 0 2 + U 1 0 1 * U 1 1 2 * M
    (∀ i, A i = A i 2 2 • U i) ∧
    inChart A 4 (1/3) (1/3) (1/12) 0 (1/3) (-1/3) (z/3) ∧
    nu 4 (1/3) = Real.log 3 / Real.log 4 ∧ (∀ M, D M = z/3 - M/9) ∧
    otherEnd 4 (1/3) (1/12) = ↑(12/11 : ℝ) ∧
    atKnot 4 (1/3) (1/3) (1/12) 1 < 1 ∧ star 4 (1/3) (1/3) (1/12) < 12/11 ∧
    (F A < L A ↔ bothSigns (D '' interval 4 (1/3) (1/3) (1/12))) ∧
    (F A < L A ↔ z ∈ Ioo x (4/11)) := by
  exact FeedbackProof.prove_chartExamples

/-- Theorem 7.7, Step 5. The series is computable on its promise, including
when r = 1. Comparison to an arbitrary rational distinguishes all three answers. -/
theorem endpointAlgorithm :
  approximable seriesPromise finiteEnd ∧
  decides seriesPromise (fun x => Irrational (nu (rat x.1) (rat x.2.1))) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 < rat x.2) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 = rat x.2) := by
  exact FeedbackProof.prove_endpointAlgorithm

end Feedback
end
