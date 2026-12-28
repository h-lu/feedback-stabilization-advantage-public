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
# Feedback rates · OneEntry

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

/-- Exact rational entries, interpreted in the reals. -/
def rational (A : Family m d) : Prop := ∀ i j l, ∃ q : ℚ, A i j l = q

/-- Integer entries, interpreted in the reals. -/
def integral (A : Family m d) : Prop := ∀ i j l, ∃ z : ℤ, A i j l = z

/-- Every mode is upper triangular. -/
def upper (A : Family m d) : Prop := ∀ i j l, l < j → A i j l = 0

/-- Every mode is invertible. -/
def regular (A : Family m d) : Prop := ∀ i, (A i).det ≠ 0

/-- Invertible upper triangular modes with strictly positive diagonals. -/
def positiveTri (A : Family m d) : Prop :=
  upper A ∧ regular A ∧ ∀ i j, 0 < A i j j

/-- Family obtained by selecting two modes in a specified order. -/
def duo (P Q : Mat d) : Family 2 d := ![P, Q]

/-- A signed integer in redundant, total natural-number notation. -/
def integer (n : ℕ) : ℤ := (n.unpair.1 : ℤ) - n.unpair.2

/-- Exact fraction. The denominator is stored one less than its positive value. -/
def rat (n : ℕ) : ℚ := (integer n.unpair.1 : ℚ) / ((n.unpair.2 : ℚ) + 1)

/-- A partial recursive Boolean program deciding P wherever D holds. -/
def decides {X : Type} [encX : Primcodable X] (D P : X → Prop) : Prop :=
  ∃ g : X →. Bool, Partrec g ∧ ∀ x, D x → ∃ b ∈ g x, (b = true ↔ P x)

/-- Many-one hardness, including totality, effectiveness and promise preservation. -/
def hard {X : Type} [encX : Primcodable X] (C : (ℕ → Prop) → Prop) (D P : X → Prop) : Prop :=
  ∀ S, C S → ∃ f : ℕ → X, Computable f ∧ ∀ n, D (f n) ∧ (S n ↔ P (f n))

/-- The standard partial recursive numbering. -/
def run (e n : ℕ) := Nat.Partrec.Code.eval (Nat.Partrec.Code.ofNatCode e) n

/-- Halting on input zero. -/
def halt (e : ℕ) : Prop := (run e 0).Dom

/-- The finite input stores m, d and m*d*d exact fractions in mode-major, row-major order. -/
abbrev Input := ℕ × ℕ × List ℕ

/-- Entry lookup. The padding value is immaterial on valid inputs. -/
def entry (z : Input) (i j l : ℕ) : ℝ :=
  rat (z.2.2[((i * z.2.1 + j) * z.2.1 + l)]?.getD 0)

/-- Read the tuple in the dimensions supplied by the input. -/
def read (z : Input) : Family z.1 z.2.1 :=
  fun i => Matrix.of fun j l => entry z i.val j.val l.val

/-- Positive dimensions, exact data length and the advertised number of distinct modes. -/
def valid (z : Input) : Prop :=
  0 < z.1 ∧ 0 < z.2.1 ∧ z.2.2.length = z.1 * z.2.1 * z.2.1 ∧ Function.Injective (read z)

/-- A record denotes exactly A, including its shape and order. -/
def presents (A : Family m d) (z : Input) : Prop :=
  valid z ∧ z.1 = m ∧ z.2.1 = d ∧ ∀ (i : Fin m) (j l : Fin d), entry z i.val j.val l.val = A i j l

/-- Equality on a rational record. -/
def equal (z : Input) := F (read z) = L (read z)

/-- A mode and its row and column. -/
abbrev Slot (m d : ℕ) := Fin m × Fin d × Fin d

/-- Change exactly the specified position. -/
def put (A : Family m d) (u : Slot m d) (t : ℝ) : Family m d :=
  fun i => Matrix.of fun j l => if (i, j, l) = u then t else A i j l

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

/-- Variable entry over the integers, with all other entries fixed. -/
def integerGain (A : Family m d) (u : Slot m d) (n : ℕ) :=
  let B := put A u (integer n)
  F B < L B

/-- Variable entry over exact rational numbers, allowing every rational code. -/
def rationalGain (A : Family m d) (u : Slot m d) (n : ℕ) :=
  let B := put A u (rat n)
  F B < L B

/-- A real approximable from below by a computable increasing rational sequence. -/
def fromBelow (α : ℝ) : Prop :=
  ∃ q : ℕ → ℕ, Computable q ∧ Monotone (fun n => rat (q n)) ∧
    Tendsto (fun n => (rat (q n) : ℝ)) atTop (𝓝 α)

/-- A real row, with first and last entries surrounding a vector of length d. -/
def padded (a : ℝ) (v : Vec d) (b : ℝ) : Vec (d+2) :=
  Fin.append (m := d+1) (n := 1) (Fin.cons (α := fun _ => ℝ) a v) ![b]

/-- Assemble the three layers of (8.2) in coordinate order. -/
def layers (a : ℝ) (U : Mat d) (row col : Vec d) : Mat (d+2) :=
  Matrix.of (Fin.append (m := d+1) (n := 1) (Fin.cons (α := fun _ => Vec (d+2)) (padded a row 0)
    (fun i => padded 0 (U i) (col i))) ![padded 0 (0 : Vec d) 1])

/-- The actual pair after applying the two prefactors in §8.2. -/
def bitPair (U : Family 2 d) (v l : Vec d) :=
  duo ((1/4 : ℝ) • layers 16 ((2 : ℝ) • U 0) 0 v)
    ((4 : ℝ) • layers (1/16) ((1/4 : ℝ) • U 1) l 0)

/-- Fixed rational similarity of (8.2) with an affine row. -/
def bitTemplate (B : ℝ → Family 2 (d+2)) : Prop :=
  ∃ (U : Family 2 d) (v l w : Vec d) (P : Mat (d+2)),
    integral U ∧ upper U ∧ (∀ i j, U i j j = 1) ∧ (∀ i, ∃ z : ℤ, v i = z) ∧
    (∀ i, ∃ q : ℚ, l i = q) ∧ (∀ i, ∃ q : ℚ, w i = q) ∧
    (∀ i j, ∃ q : ℚ, P i j = q) ∧ P.det ≠ 0 ∧
    ∀ (t : ℝ) i, P * bitPair U v (l + t • w) i = B t i * P

/-- Subsequence multiplicity, counting choices of positions, including repeated values. -/
def multiplicity (ξ w : Word 2) : ℕ := w.sublists.count ξ

/-- The pattern (10)^k. -/
def alternating (k : ℕ) : Word 2 := (List.replicate k [1,0]).flatten

/-- Cᵢ in §8.2 with zero-based index i. -/
def doubled (i : Fin k) (w : Word 2) : ℕ :=
  multiplicity (alternating (i.val+1) ++ [0] ++ alternating (k-(i.val+1))) w

/-- Q in (8.1), homogenized monomial by monomial to handle C = 0. -/
def homogenized (p : MvPolynomial (Fin k) ℤ) (w : Word 2) : ℝ :=
  let C : ℝ := multiplicity (alternating k) w
  ∑ t ∈ p.support, (p.coeff t : ℝ) * C ^ (max 1 p.totalDegree - ∑ i, t i) *
    ∏ i, (2 * (doubled i w : ℝ)) ^ (t i)

/-- Binary word sign polynomial (8.1). -/
def wordTest (p : MvPolynomial (Fin (k+1)) ℤ) (e : ℕ) (w : Word 2) : ℝ :=
  let C : ℝ := multiplicity (alternating (k+1)) w
  let D : ℝ := multiplicity (alternating (k+2)) w
  homogenized p w ^ 2 + (2 * (doubled (0 : Fin (k+1)) w : ℝ) - e*C) ^ 2 +
    C ^ 2 * D ^ 2 - C ^ 2 / 2

/-- End padding that does not affect any count used in the polynomial. -/
def pad (n : ℕ) (w : Word 2) (j : ℕ) := List.replicate n 0 ++ w ++ List.replicate j 1

/-- The scalar coefficient of a middle-block product. -/
def midWeight (w : Word 2) : ℝ := 2 ^ w.count 0 * (1/4) ^ w.count 1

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
  sorry

/-- Corollary 8.3. Every such cut is realized with nonconstant affine dependence on t.
The same entry and change of basis work for the whole interval of rational parameters. -/
theorem leftCuts :
  ∀ α ∈ Ioo (0 : ℝ) 1, fromBelow α →
    ∃ (d : ℕ) (A : Family 2 (d+2)) (u : Slot 2 (d+2)) (a b : ℚ),
      rational A ∧ positiveTri A ∧ L A = 1 ∧ u.2.1 < u.2.2 ∧ a ≠ 0 ∧
      let B := fun t : ℝ => put A u ((a : ℝ)*t + b)
      bitTemplate B ∧
      ∀ t ∈ Icc (0 : ℚ) 1, L (B t) = 1 ∧ (F (B t) < L (B t) ↔ (t : ℝ) < α) := by
  sorry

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
  sorry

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
  sorry

end Feedback
end
