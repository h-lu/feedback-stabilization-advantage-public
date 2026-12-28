module

public import Statement
public import FeedbackRates.Proofs.GridThreshold
public import FeedbackRates.Proofs.CountLevels
public import FeedbackRates.Proofs.StrictHierarchy
public import FeedbackRates.Proofs.GridHardness

/-!
# Feedback rates · Changes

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

/-- Theorem 10.2. The dimension constant depends only on m and γ. The dimension and
fixed modes are chosen before the source problem and before its input. -/
theorem changeBound :
  ∀ m : ℕ, 2 ≤ m → ∀ γ : ℚ, 1 < γ → γ < m →
    ∃ C : ℕ, 0 < C ∧ ∀ a b : ℚ, 0 < a → a ≤ b → ∀ k : ℕ, levelCount a b γ k → 1 ≤ k →
      changeComplete (2*k) (separated m a b γ) strict ∧
      ∃ (d : ℕ) (A : Family m d) (i : Fin m), 0 < d ∧ d ≤ C*k ∧ rational A ∧
        changeComplete (2*k) (gridSlice A i a b γ k) strict ∧
        ∀ g : ℕ × ℕ → Bool, Computable g → (∀ x, g (x,0) = false) →
          (∀ x s, changes (fun n => g (x,n)) s ≤ 2*k) →
          ∃ f : ℕ → Input, Computable f ∧ ∀ x, gridSlice A i a b γ k (f x) ∧
            ∃ s, ∀ t ≥ s, respond a γ k (changes (fun n => g (x,n)) t) (f x) := by
  exact FeedbackProof.prove_changeBound

/-- §10.2. The threshold count is uniformly computable from fractions, including
the case where b/a is an exact power. No real logarithm oracle is supplied. -/
theorem countLevels :
  ∃ f : ℕ × ℕ × ℕ → ℕ, Computable f ∧ ∀ i j h,
    let a := rat i
    let b := rat j
    let γ := rat h
    0 < a → a ≤ b → 1 < γ → ∀ n, levelCount a b γ n ↔ n = f (i,j,h) := by
  exact FeedbackProof.prove_countLevels

/-- §10.2. No gain at k = 0 or γ ≥ m. Each higher threshold uses one strict
and one weak comparison. -/
theorem thresholds :
  ∀ m : ℕ, 2 ≤ m → ∀ a b γ : ℚ, 0 < a → a ≤ b → 1 < γ →
    ∀ k : ℕ, levelCount a b γ k → ∀ z, separated m a b γ z →
      ((k = 0 ∨ (m : ℚ) ≤ γ) → equal z) ∧
      (strict z ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
        F (read z) < ↑(a * γ ^ j) ∧ ↑(a * γ ^ j) ≤ L (read z)) := by
  exact FeedbackProof.prove_thresholds

/-- §10.2. Strictness of the hierarchy and the difference characterization at level two. -/
theorem changeHierarchy :
  (∀ n : ℕ, 1 ≤ n → ∃ S, nCE n S ∧ ¬ nCE (n-1) S) ∧
  ∀ S : ℕ → Prop, nCE 2 S ↔ ∃ U V, REPred U ∧ REPred V ∧ (∀ x, S x ↔ U x ∧ ¬ V x) := by
  exact FeedbackProof.prove_changeHierarchy

end Feedback
end
