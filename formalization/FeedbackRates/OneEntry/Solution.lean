module

public import FeedbackRates.OneEntry.Statement
public import FeedbackRates.Proofs.SingleSlot
public import FeedbackRates.Proofs.BinaryReduction
public import FeedbackRates.Proofs.UndecidableCut

/-!
# Feedback rates · OneEntry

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

/-- Theorem 8.2, last assertion, and Corollary 8.3, last assertion. At most two
closed intervals, possibly empty or unbounded. Each fixed pair has its own integer
algorithm. No universal reduction to the rational-parameter problem is possible. -/
theorem oneParameter :
  ∀ (d : ℕ) (A : Family 2 d) (a b : Fin d), critical A a b →
    ∀ u : Slot 2 d, u.2.1 < u.2.2 →
      (∃ I J : Set ℝ, IsClosed I ∧ IsClosed J ∧ I.OrdConnected ∧ J.OrdConnected ∧
        {t | F (put A u t) = L (put A u t)} = I ∪ J) ∧
      ComputablePred (integerGain A u) ∧
      ¬ hard REPred (fun _ => True) (rationalGain A u) := by
  exact FeedbackProof.prove_oneParameter

/-- Corollary 8.3. Every such cut is realized with nonconstant affine dependence on t.
The same entry and change of basis work for the whole interval of rational parameters. -/
theorem leftCuts :
  ∀ α ∈ Ioo (0 : ℝ) 1, fromBelow α →
    ∃ (d : ℕ) (A : Family 2 (d+2)) (u : Slot 2 (d+2)) (a b : ℚ),
      rational A ∧ positiveTri A ∧ L A = 1 ∧ u.2.1 < u.2.2 ∧ a ≠ 0 ∧
      let B := fun t : ℝ => put A u ((a : ℝ)*t + b)
      bitTemplate B ∧
      ∀ t ∈ Icc (0 : ℚ) 1, L (B t) = 1 ∧ (F (B t) < L (B t) ↔ (t : ℝ) < α) := by
  exact FeedbackProof.prove_leftCuts

/-- Theorem D and Corollary 8.3. A single varying rational entry can be undecidable
even in a fixed positive-diagonal pair of the two-critical type. -/
theorem undecidableEntry :
  ∃ (d : ℕ) (A : Family 2 (d+2)) (a b : Fin (d+2)) (u : Slot 2 (d+2))
      (c l : ℚ) (α : ℝ),
    rational A ∧ u.2.1 < u.2.2 ∧ c ≠ 0 ∧ α ∈ Ioo (0 : ℝ) 1 ∧ fromBelow α ∧
    bitTemplate (fun t : ℝ => put A u ((c : ℝ)*t + l)) ∧
    (∀ t ∈ Icc (0 : ℚ) 1, F (put A u ↑(c*t+l)) < 1 ↔ (t : ℝ) < α) ∧
    ¬ decides (fun n => rat n ∈ Icc (0 : ℚ) 1) (fun n => (rat n : ℝ) < α) ∧
    (∀ q : ℚ, let B := put A u q
              positiveTri B ∧ L B = 1 ∧ critical B a b ∧ Function.Injective B) ∧
    REPred (rationalGain A u) ∧ ¬ ComputablePred (rationalGain A u) ∧
    ¬ decides (fun z => ∃ q : ℚ, presents (put A u q) z) equal := by
  exact FeedbackProof.prove_undecidableEntry

/-- §8.2, Steps 1–2. Existence of the polynomial for the chosen numbering is
a conclusion. So are the exact sign test, rational linear representation and
transfer through the two matrices (8.2), including the padding limit (8.4). -/
theorem subsequenceReduction :
  ∃ (k d : ℕ) (p : MvPolynomial (Fin (k+1)) ℤ) (U : Family 2 d)
      (v l x y : Vec d), 1 ≤ k ∧ 0 < d ∧ integral U ∧ upper U ∧ (∀ i j, U i j j = 1) ∧
    (∀ i, ∃ n : ℤ, v i = n) ∧ (∀ i, ∃ a b c : ℚ, l i = a ∧ x i = b ∧ y i = c) ∧
    ∀ e : ℕ,
      let r := l + (e : ℝ) • x + ((e : ℝ)^2) • y
      let A := bitPair U v r
      let T := normalizedBlock A 0 (Fin.last (d+1))
      let s := fun w => prod T w 0 (Fin.last (d+1))
      (halt e ↔ ∃ z : Fin (k+1) → ℕ, z 0 = e ∧ MvPolynomial.eval (fun i => (z i : ℤ)) p = 0) ∧
      (∀ w, wordTest p e w = dotProduct r ((prod U w).mulVec v)) ∧
      (∀ w n j, wordTest p e (pad n w j) = wordTest p e w) ∧
      (∃ w, 0 < wordTest p e w) ∧ (halt e ↔ ∃ w, wordTest p e w < 0) ∧
      (∀ w, Tendsto (fun n => s (pad n w n) / ((2 : ℝ)^n * (1/4)^n)) atTop
        (𝓝 (16/3 * midWeight w * wordTest p e w))) ∧
      L A = 1 ∧ (halt e ↔ F A < L A) := by
  exact FeedbackProof.prove_subsequenceReduction

end Feedback
end
