module

public import FeedbackRates.Coupling.Statement
public import FeedbackRates.Proofs.TriRates
public import FeedbackRates.Proofs.Coupling
public import FeedbackRates.Proofs.PositiveExample
public import FeedbackRates.Proofs.LineTest
public import FeedbackRates.Proofs.HalfLine

/-!
# Feedback rates · Coupling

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

/-- (7.1) and §8. Frequency optimization for all family sizes and the diagonal lower bound. -/
theorem triangularRates :
  (∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d, regular A → upper A →
    IsLeast ((fun p => sSup (Set.range (diagCost A p))) '' frequencies m) (Real.log (L A))) ∧
  (∀ d : ℕ, 0 < d → ∀ A : Family 2 d, regular A → upper A →
    IsLeast (roof A '' Icc (0 : ℝ) 1) (Real.log (L A)) ∧
    (∀ j, min (line A j 0) (line A j 1) ≤ Real.log (F A)) ∧
    (optimum A 0 ∨ optimum A 1 ∨ (∃ p q, optimum A p ∧ optimum A q ∧ p ≠ q) ∨
      (∃ p j, optimum A p ∧ line A j p = roof A p ∧ line A j 0 = line A j 1) → F A = L A)) := by
  exact FeedbackProof.prove_triangularRates

/-- Theorem 7.1. Existence is included. The criterion works for every allowed choice
of dominant words and vectors. A negative ratio reduces the test to nonvanishing. -/
theorem coupling :
  ∀ (d : ℕ) (A : Family 2 d) (a b : Fin d), critical A a b →
    (∃ X Y l v, signData A a b X Y l v) ∧
    ∀ X Y l v, signData A a b X Y l v →
      (F A < L A ↔ bothSigns (signs A a b l v)) ∧
      ((∃ i, A i a a / A i b b < 0) →
        (F A < L A ↔ ∃ t ∈ signs A a b l v, t ≠ 0)) := by
  exact FeedbackProof.prove_coupling

/-- Example 7.2. The specified dominant letters, row and column give the two
pairings on the empty word and [0,1]. The two subblocks minimize at opposite ends. -/
theorem positiveExample :
  let A := duo !![2,0,0; 0,1/4,1/2; 0,0,1/2] !![1/2,-8,3/2; 0,1/4,0; 0,0,2]
  let l : Vec 3 := ![1,0,0]
  let v : Vec 3 := ![1,0,1]
  let T := normalizedBlock A 0 2
  let block (j : Fin 3) : Family 2 2 := fun i => (A i).submatrix
    (fun t : Fin 2 => j + t.castSucc) (fun t : Fin 2 => j + t.castSucc)
  positiveTri A ∧ critical A 0 2 ∧ optimum A (1/2) ∧ L A = 1 ∧
  signData A 0 2 [0] [1] l v ∧ dotProduct l v = 1 ∧
  dotProduct l ((prod T []).mulVec v) = 1 ∧
  dotProduct l ((prod T [0,1]).mulVec v) = -9/4 ∧
  bothSigns (signs A 0 2 l v) ∧ F A < 1 ∧
  optimum (block 0) 1 ∧ optimum (block 1) 0 ∧
  ∀ j : Fin 3, j.val < 2 → F (block j) = L (block j) := by
  exact FeedbackProof.prove_positiveExample

/-- Theorem 7.3 in a basis starting on the common line. In the second test the
same permutation is applied to the planar block and all its scalars. -/
theorem lineTest :
  ∀ A : Family 2 2, regular A → upper A →
    (F A < L A ↔ ∃ σ : Equiv.Perm (Fin 2), crossTest (A ∘ σ)) ∧
    ∀ (k : ℕ) (r : Fin 2 → Fin k → ℝ), 0 < k → (∀ i j, 0 < r i j) →
      (F (extend A r) < L (extend A r) ↔
        ∃ σ : Equiv.Perm (Fin 2), crossTest (A ∘ σ) ∧ scalarTest (A ∘ σ) (r ∘ σ)) := by
  exact FeedbackProof.prove_lineTest

/-- Proposition 7.6. A given optimal ordered pair determines the normalization.
If both determinants are positive the answer is a single invariant half-line test. -/
theorem halfLine :
  ∀ (m : ℕ) (A : Family m 2), regular A → upper A →
    ∀ i j, crossing (duo (A i) (A j)) → ¬ Commute (A i) (A j) →
    L (duo (A i) (A j)) = L A →
      (((A i).det < 0 ∨ (A j).det < 0) → F A < L A) ∧
      (0 < (A i).det → 0 < (A j).det →
        ∃ s u : ℝ, s ≠ 0 ∧ newOffset (A i) s u = 0 ∧ newOffset (A j) s u = 1 ∧
          1 < newSlope (A i) ∧ newSlope (A j) ∈ Ioo (0 : ℝ) 1 ∧
          (F A = L A ↔ ∃ r : ℝ, ∀ h, 0 < newSlope (A h) ∧
            0 ≤ (newSlope (A h) - 1) * r + newOffset (A h) s u)) := by
  exact FeedbackProof.prove_halfLine

end Feedback
end
