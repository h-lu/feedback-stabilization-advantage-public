module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.List.Sublists
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Feedback rates · Coupling

Haibo Lu, *When does state feedback improve the rate of a linear switched system?*
Draft for semantic review. These theorem bodies are deliberate placeholders.
Generated from Statement.lean. Original Lean source licensed under Apache-2.0.
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace Feedback
variable {m d k : ℕ}

/-- A column of d real coordinates. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- A square real matrix acting on columns. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- m indexed modes on d coordinates. Exact counts use injectivity. -/
abbrev Family (m d : ℕ) := Fin m → Mat d

/-- Letters are recorded from the first step to the last. -/
abbrev Word (m : ℕ) := List (Fin m)

/-- The last letter acts on the left. The empty product is the identity. -/
def prod (A : Family m d) (w : Word m) : Mat d := (w.map A).reverse.prod

/-- First n letters of a signal, including the empty prefix at n = 0. -/
def first (σ : ℕ → Fin m) (n : ℕ) : Word m := (List.range n).map σ

/-- The Euclidean norm in coordinates, independent of the default Pi norm. -/
def eucl (x : Vec d) : ℝ := Real.sqrt (∑ j, (x j) ^ 2)

/-- At rate r, the same C bounds all times along this trajectory. -/
def boundedAt (A : Family m d) (N : Vec d → ℝ) (r C : ℝ)
    (σ : ℕ → Fin m) (x : Vec d) : Prop :=
  ∀ n : ℕ, N ((prod A (first σ n)).mulVec x) ≤ C * r ^ n * N x

/-- Positive rates achievable with one signal and one constant on the entire space. -/
def commonRates (A : Family m d) (N : Vec d → ℝ) : Set ℝ :=
  {r | 0 < r ∧ ∃ σ C, 0 < C ∧ ∀ x, boundedAt A N r C σ x}

/-- Positive rates achievable for a specified initial vector. -/
def pointRates (A : Family m d) (N : Vec d → ℝ) (x : Vec d) : Set ℝ :=
  {r | 0 < r ∧ ∃ σ C, 0 < C ∧ boundedAt A N r C σ x}

/-- The open-loop rate. The signal is chosen before the initial state. -/
def L (A : Family m d) : ℝ := sInf (commonRates A eucl)

/-- The worst optimal rate over nonzero initial states. Both choices may depend on x. -/
def F (A : Family m d) : ℝ :=
  sSup {v | ∃ x : Vec d, x ≠ 0 ∧ v = sInf (pointRates A eucl x)}

/-- Every mode is upper triangular. -/
def upper (A : Family m d) : Prop := ∀ i j l, l < j → A i j l = 0

/-- Every mode is invertible. -/
def regular (A : Family m d) : Prop := ∀ i, (A i).det ≠ 0

/-- Invertible upper triangular modes with strictly positive diagonals. -/
def positiveTri (A : Family m d) : Prop :=
  upper A ∧ regular A ∧ ∀ i j, 0 < A i j j

/-- Family obtained by selecting two modes in a specified order. -/
def duo (P Q : Mat d) : Family 2 d := ![P, Q]

/-- A and all scalar coordinates share the same letter at each step. -/
def extend (A : Family m d) (r : Fin m → Fin k → ℝ) : Family m (d + k) :=
  fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (A i) 0 0 (Matrix.diagonal (r i)))

/-- Expected log modulus of a diagonal entry under any mode frequency vector. -/
def diagCost (A : Family m d) (p : Fin m → ℝ) (j : Fin d) :=
  ∑ i, p i * Real.log |A i j j|

/-- All frequency vectors of m letters. -/
def frequencies (m : ℕ) := {p : Fin m → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- One of the diagonal lines for a pair. -/
def line (A : Family 2 d) (j : Fin d) (p : ℝ) :=
  (1-p) * Real.log |A 0 j j| + p * Real.log |A 1 j j|

/-- Maximum of the diagonal lines. -/
def roof (A : Family 2 d) (p : ℝ) := sSup (Set.range fun j => line A j p)

/-- An optimal frequency for the diagonal maximum. -/
def optimum (A : Family 2 d) (p : ℝ) :=
  p ∈ Icc (0 : ℝ) 1 ∧ ∀ q ∈ Icc (0 : ℝ) 1, roof A p ≤ roof A q

/-- Two nonconstant critical indices, the others strictly lower, with a unique
interior minimizer. The indices appear in the original coordinate order. -/
def critical (A : Family 2 d) (a b : Fin d) :=
  regular A ∧ upper A ∧ a < b ∧
  ∃ p ∈ Ioo (0 : ℝ) 1, optimum A p ∧ (∀ q, optimum A q → q = p) ∧
    line A a 0 ≠ line A a 1 ∧ line A b 0 ≠ line A b 1 ∧
    line A a p = roof A p ∧ line A b p = roof A p ∧
    ∀ j, j ≠ a → j ≠ b → line A j p < roof A p

/-- The contiguous principal block divided by its last diagonal entry.
Rows and columns outside the interval are padded by zeros. -/
def normalizedBlock (A : Family 2 d) (a b : Fin d) : Family 2 d :=
  fun i => Matrix.of fun j l =>
    if a ≤ j ∧ j ≤ b ∧ a ≤ l ∧ l ≤ b then A i j l / A i b b else 0

/-- All noncritical diagonal moduli, including outside the block, must be smaller. -/
def dominant (A : Family 2 d) (a b : Fin d) (w : Word 2) : Prop :=
  ∀ j, j ≠ a → j ≠ b →
    |prod A w j j| < min |prod A w a a| |prod A w b b|

/-- Both dominant words and both normalized eigenvectors of (7.3)–(7.4). -/
def signData (A : Family 2 d) (a b : Fin d) (X Y : Word 2) (l v : Vec d) : Prop :=
  let T := normalizedBlock A a b
  let U := prod T X
  let V := prod T Y
  dominant A a b X ∧ dominant A a b Y ∧ 1 < U a a ∧ 0 < V a a ∧ V a a < 1 ∧
    Matrix.vecMul l U = U a a • l ∧ l a = 1 ∧ V.mulVec v = v ∧ v b = 1

/-- All pairings, explicitly including the empty product. -/
def signs (A : Family 2 d) (a b : Fin d) (l v : Vec d) :=
  Set.range (fun w => dotProduct l ((prod (normalizedBlock A a b) w).mulVec v))

/-- Strictly positive and strictly negative values must both occur. -/
def bothSigns (S : Set ℝ) := (∃ x ∈ S, x < 0) ∧ (∃ y ∈ S, 0 < y)

/-- First line of (7.8) for an ordered upper triangular pair. -/
def crossing (A : Family 2 2) :=
  |A 0 0 0| > max |A 1 0 0| |A 0 1 1| ∧ |A 1 1 1| > max |A 0 1 1| |A 1 0 0|

/-- All tests of (7.8), including noncommutation and a negative determinant. -/
def crossTest (A : Family 2 2) :=
  crossing A ∧ ¬ Commute (A 0) (A 1) ∧ ∃ i, (A i).det < 0

/-- Strict weighted log inequality (7.9) on each scalar. -/
def scalarTest (A : Family 2 2) (r : Fin 2 → Fin k → ℝ) :=
  ∀ j, Real.log |A 1 1 1 / A 1 0 0| * Real.log (|A 0 1 1| / r 0 j) +
    Real.log |A 0 0 0 / A 0 1 1| * Real.log (|A 1 1 1| / r 1 j) > 0

/-- Slope after an affine change of the direction coordinate, t ↦ s t + u.
The resulting action is obtained by conjugation. -/
def newSlope (P : Mat 2) := P 0 0 / P 1 1

/-- Translation of t ↦ s f((t-u)/s) + u, where f is induced by P. -/
def newOffset (P : Mat 2) (s u : ℝ) := s * P 0 1 / P 1 1 + (1-newSlope P) * u

/-- (7.1) and §8. Frequency optimization for all family sizes and the diagonal lower bound. -/
theorem triangularRates :
  (∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d, regular A → upper A →
    IsLeast ((fun p => sSup (Set.range (diagCost A p))) '' frequencies m) (Real.log (L A))) ∧
  (∀ d : ℕ, 0 < d → ∀ A : Family 2 d, regular A → upper A →
    IsLeast (roof A '' Icc (0 : ℝ) 1) (Real.log (L A)) ∧
    (∀ j, min (line A j 0) (line A j 1) ≤ Real.log (F A)) ∧
    (optimum A 0 ∨ optimum A 1 ∨ (∃ p q, optimum A p ∧ optimum A q ∧ p ≠ q) ∨
      (∃ p j, optimum A p ∧ line A j p = roof A p ∧ line A j 0 = line A j 1) → F A = L A)) := by
  sorry

/-- Theorem 7.1. Existence is included. The criterion works for every allowed choice
of dominant words and vectors. A negative ratio reduces the test to nonvanishing. -/
theorem coupling :
  ∀ (d : ℕ) (A : Family 2 d) (a b : Fin d), critical A a b →
    (∃ X Y l v, signData A a b X Y l v) ∧
    ∀ X Y l v, signData A a b X Y l v →
      (F A < L A ↔ bothSigns (signs A a b l v)) ∧
      ((∃ i, A i a a / A i b b < 0) →
        (F A < L A ↔ ∃ t ∈ signs A a b l v, t ≠ 0)) := by
  sorry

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
  sorry

/-- Theorem 7.3 in a basis starting on the common line. In the second test the
same permutation is applied to the planar block and all its scalars. -/
theorem lineTest :
  ∀ A : Family 2 2, regular A → upper A →
    (F A < L A ↔ ∃ σ : Equiv.Perm (Fin 2), crossTest (A ∘ σ)) ∧
    ∀ (k : ℕ) (r : Fin 2 → Fin k → ℝ), 0 < k → (∀ i j, 0 < r i j) →
      (F (extend A r) < L (extend A r) ↔
        ∃ σ : Equiv.Perm (Fin 2), crossTest (A ∘ σ) ∧ scalarTest (A ∘ σ) (r ∘ σ)) := by
  sorry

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
  sorry

end Feedback
end
