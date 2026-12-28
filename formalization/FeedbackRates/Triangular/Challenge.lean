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
# Feedback rates · Triangular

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

/-- A signed integer in redundant, total natural-number notation. -/
def integer (n : ℕ) : ℤ := (n.unpair.1 : ℤ) - n.unpair.2

/-- Exact fraction. The denominator is stored one less than its positive value. -/
def rat (n : ℕ) : ℚ := (integer n.unpair.1 : ℚ) / ((n.unpair.2 : ℚ) + 1)

/-- All precision requests n require a rational within 2^(-n), with termination on the promise. -/
def approximable {X : Type} [encX : Primcodable X] (D : X → Prop) (v : X → ℝ) : Prop :=
  ∃ g : X × ℕ →. ℕ, Partrec g ∧
    ∀ x, D x → ∀ n : ℕ, ∃ q ∈ g (x, n), |(rat q : ℝ) - v x| ≤ (2 : ℝ)⁻¹ ^ n

/-- A partial recursive Boolean program deciding P wherever D holds. -/
def decides {X : Type} [encX : Primcodable X] (D P : X → Prop) : Prop :=
  ∃ g : X →. Bool, Partrec g ∧ ∀ x, D x → ∃ b ∈ g x, (b = true ↔ P x)

/-- P agrees on D with a predicate from the indicated class. -/
def onDomain {X : Type} (C : (X → Prop) → Prop) (D P : X → Prop) : Prop :=
  ∃ Q, C Q ∧ ∀ x, D x → (Q x ↔ P x)

/-- Many-one hardness, including totality, effectiveness and promise preservation. -/
def hard {X : Type} [encX : Primcodable X] (C : (ℕ → Prop) → Prop) (D P : X → Prop) : Prop :=
  ∀ S, C S → ∃ f : ℕ → X, Computable f ∧ ∀ n, D (f n) ∧ (S n ↔ P (f n))

/-- Membership on the promise and hardness from all natural-number sets of the class. -/
def complete {X : Type} [encX : Primcodable X] (C : (ℕ → Prop) → Prop)
    (CX : (X → Prop) → Prop) (D P : X → Prop) : Prop := onDomain CX D P ∧ hard C D P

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

/-- Strict improvement on a rational record. -/
def strict (z : Input) := F (read z) < L (read z)

/-- A mode and its row and column. -/
abbrev Slot (m d : ℕ) := Fin m × Fin d × Fin d

/-- Change exactly the specified position. -/
def put (A : Family m d) (u : Slot m d) (t : ℝ) : Family m d :=
  fun i => Matrix.of fun j l => if (i, j, l) = u then t else A i j l

/-- A rational pair in the indicated size, allowing repeated letters. -/
def pairData (d : ℕ) (z : Input) := z.1 = 2 ∧ z.2.1 = d ∧ z.2.2.length = 2*d*d

/-- Read a pair from a record of the indicated size. -/
def pairAt (d : ℕ) (z : Input) : Family 2 d :=
  fun i => Matrix.of fun j l => entry z i.val j.val l.val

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

/-- Read a square pair in the size carried by the record. -/
def suppliedPair (z : Input) := pairAt z.2.1 z

/-- The promise identifies neither critical index to the algorithm. -/
def criticalData (z : Input) :=
  pairData z.2.1 z ∧ ∃ a b, critical (suppliedPair z) a b

/-- Positive diagonals in dimension three. The two letters need not be different. -/
def orderThree (z : Input) := pairData 3 z ∧ positiveTri (pairAt 3 z)

/-- The strict, exactly two critical indices promise of Theorem 7.7. -/
def threeSeparated (z : Input) := orderThree z ∧ criticalData z

/-- Only two different strict upper entries of the same letter are free. -/
def allowedSlots (u v : Slot m d) :=
  u.1 = v.1 ∧ u ≠ v ∧ u.2.1 < u.2.2 ∧ v.2.1 < v.2.2

/-- Two exact parameters, all other entries unchanged. -/
def fill (A : Family m d) (u v : Slot m d) (x y : ℝ) := put (put A u x) v y

/-- Parameter domain for two-entry variations. With integer parameters, other
entries of the matrix may still be rational. -/
def parameters (ints : Bool) (x : ℝ) :=
  if ints then (∃ z : ℤ, x = z) else (∃ q : ℚ, x = q)

/-- The exact input promise for a two-entry template. -/
def twoSlots (A : Family m d) (u v : Slot m d) (ints : Bool) (z : Input) :=
  ∃ x y, parameters ints x ∧ parameters ints y ∧ presents (fill A u v x y) z

/-- Completeness and an explicit reduction from halting in this same slice. -/
def slotComplete (A : Family m d) (u v : Slot m d) (ints : Bool) :=
  complete REPred REPred (twoSlots A u v ints) strict ∧
  ∃ f : ℕ → Input, Computable f ∧ ∀ e, twoSlots A u v ints (f e) ∧ (halt e ↔ strict (f e))

/-- §8 opening. Uniform computation of L and semidecision of strict gain for arbitrary
rational invertible triangular families. -/
theorem triangularAlgorithm :
  let D := fun z => valid z ∧ regular (read z) ∧ upper (read z)
  approximable D (fun z => L (read z)) ∧ onDomain REPred D strict := by
  sorry

/-- Theorem 7.1 and the paragraph following Theorem 7.7. Signs are checked separately
within each mode. There can be arbitrary further coordinates outside the critical block. -/
theorem signAlgorithm :
  onDomain REPred criticalData strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧
      ∃ i, suppliedPair z i a a / suppliedPair z i b b < 0) strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧ b.val = a.val + 2 ∧
      ∀ i j, a ≤ j → j ≤ b → 0 < suppliedPair z i a a * suppliedPair z i j j) strict := by
  sorry

/-- Theorem D and Theorem 7.7. Both sides are decidable on all positive triangular
rational triples. The separated subproblem also has its own decision obligation. -/
theorem orderThreeDecision :
  decides orderThree equal ∧ decides orderThree strict ∧
    decides threeSeparated equal ∧ decides threeSeparated strict := by
  sorry

/-- Theorem D, Theorem 8.1. One column of one mode in order six. Clearing a single
common denominator gives the integer version with exactly the same positive diagonals
up to this fixed factor. -/
theorem sixDimensional :
  ∃ (m D : ℕ) (A : Family m 6) (u v : Slot m 6),
    2 ≤ m ∧ 1 < D ∧ rational A ∧ positiveTri A ∧ L A = 1 ∧
    allowedSlots u v ∧ u.2.2 = v.2.2 ∧
    (∀ x y : ℚ, Function.Injective (fill A u v x y) ∧
      positiveTri (fill A u v x y) ∧ L (fill A u v x y) = 1) ∧
    slotComplete A u v false ∧
    let B := fun i => (D : ℝ) • A i
    integral B ∧ positiveTri B ∧ L B = D ∧ slotComplete B u v true ∧
      (∀ x y : ℤ, integral (fill B u v x y) ∧ positiveTri (fill B u v x y) ∧
        L (fill B u v x y) = D) := by
  sorry

/-- Theorem D, Theorem 8.2. Two integer entries in one row of one rational mode.
The dimension and the two critical indices are fixed, as are both diagonals. -/
theorem twoModes :
  ∃ (d : ℕ) (A : Family 2 d) (u v : Slot 2 d) (a b : Fin d),
    rational A ∧ positiveTri A ∧ L A = 1 ∧ allowedSlots u v ∧ u.2.1 = v.2.1 ∧
    (∀ x y : ℚ, let B := fill A u v x y
                Function.Injective B ∧ positiveTri B ∧ L B = 1 ∧ critical B a b ∧ optimum B (1/2)) ∧
    slotComplete A u v true ∧ slotComplete A u v false := by
  sorry

end Feedback
end
