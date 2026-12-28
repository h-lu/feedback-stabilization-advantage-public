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
# Feedback rates · Accuracy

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

/-- A signed integer in redundant, total natural-number notation. -/
def integer (n : ℕ) : ℤ := (n.unpair.1 : ℤ) - n.unpair.2

/-- Exact fraction. The denominator is stored one less than its positive value. -/
def rat (n : ℕ) : ℚ := (integer n.unpair.1 : ℚ) / ((n.unpair.2 : ℚ) + 1)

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

/-- A specified exact number of modes and a specified dimension. -/
def shape (m d : ℕ) (z : Input) := valid z ∧ z.1 = m ∧ z.2.1 = d

/-- A mode and its row and column. -/
abbrev Slot (m d : ℕ) := Fin m × Fin d × Fin d

/-- Change exactly the specified position. -/
def put (A : Family m d) (u : Slot m d) (t : ℝ) : Family m d :=
  fun i => Matrix.of fun j l => if (i, j, l) = u then t else A i j l

/-- All integer values of one entry of a fixed family, in exact input notation. -/
def intSlice (A : Family m d) (u : Slot m d) (z : Input) : Prop :=
  ∃ t : ℤ, presents (put A u t) z

/-- Both branches of Theorem 10.1 with the exact specified shape. -/
def fixedPromise (m d : ℕ) (c : ℚ) (z : Input) :=
  shape m d z ∧ L (read z) = 1 ∧ (F (read z) = c ∨ F (read z) = 1)

/-- Feedback rate equal to the specified rational. -/
def fast (c : ℚ) (z : Input) := F (read z) = c

/-- A positive promised gap, with the lower endpoint 1/m excluded. -/
def admissible (m : ℕ) (c : ℚ) := 1 / (m : ℚ) < c ∧ c < 1

/-- The estimator is a partial recursive rational-output program. It must terminate
with the stated absolute error on every promised record. -/
def achieves (m d : ℕ) (g : Input →. ℕ) (e : ℝ) : Prop :=
  Partrec g ∧ ∀ z, shape m d z → L (read z) = 1 →
    ∃ q ∈ g z, |(rat q : ℝ) - L (read z) / F (read z)| ≤ e

/-- The displayed slice has one varying integer in otherwise fixed rational data. -/
def fixedHardness (m d : ℕ) (c : ℚ) : Prop :=
  complete REPred REPred (fixedPromise m d c) (fast c) ∧
  ¬ decides (fixedPromise m d c) (fast c) ∧
  ∃ (A : Family m d) (u : Slot m d), rational A ∧
    complete REPred REPred (fun z => intSlice A u z ∧ fixedPromise m d c z) (fast c) ∧
    ∃ (f : ℕ → Input) (v : ℕ → ℕ), Computable f ∧ Computable v ∧
      ∀ e, presents (put A u (integer (v e))) (f e) ∧ fixedPromise m d c (f e) ∧
        (halt e → F (read (f e)) = c) ∧ (¬ halt e → F (read (f e)) = 1)

/-- Number of changes in the first s transitions, from stage zero through stage s. -/
def changes (g : ℕ → Bool) (s : ℕ) : ℕ :=
  ((Finset.range s).filter (fun i => g i ≠ g (i + 1))).card

/-- Bounded mind changes. The computable guesses start with equality, encoded by false,
and eventually give the correct Boolean answer on the promise. -/
def guesses {X : Type} [encX : Primcodable X] (n : ℕ) (D P : X → Prop) : Prop :=
  ∃ g : X × ℕ → Bool, Computable g ∧ ∀ x, D x →
    g (x, 0) = false ∧ (∀ s, changes (fun i => g (x, i)) s ≤ n) ∧
    ∃ s, ∀ t ≥ s, (g (x,t) = true ↔ P x)

/-- n-c.e. sets, with no promise on the source. -/
def nCE (n : ℕ) (S : ℕ → Prop) := guesses n (fun _ => True) S

/-- Completeness includes one computable approximation on the promise
and hardness. Stabilization times may depend on the input. -/
def changeComplete (n : ℕ) (D P : Input → Prop) :=
  guesses n D P ∧ hard (nCE n) D P ∧ ¬ guesses (n - 1) D P

/-- Complementary semidecidability. -/
def coCE {X : Type} [encX : Primcodable X] (P : X → Prop) := REPred (fun x => ¬ P x)

/-- Only the two rational numbers c and one are allowed, for either rate. -/
def twoValues (m : ℕ) (c : ℚ) (z : Input) : Prop :=
  valid z ∧ z.1 = m ∧ (F (read z) = c ∨ F (read z) = 1) ∧
    (L (read z) = c ∨ L (read z) = 1)

/-- The three promises of Corollary 10.3 over an arbitrary prescribed base domain. -/
def twoClasses (D : Input → Prop) (c : ℚ) : Prop :=
  changeComplete 2 D strict ∧ ¬ onDomain REPred D strict ∧ ¬ onDomain REPred D equal ∧
  complete REPred REPred (fun z => D z ∧ L (read z) = 1) strict ∧
  complete REPred REPred (fun z => D z ∧ F (read z) = c) equal ∧
  complete coCE coCE (fun z => D z ∧ F (read z) = c) strict

/-- (10.1). A computable halting reduction with two integer letters and a single
varying entry of letter zero, including the survival assertion for every prefix. -/
theorem idleCode :
  ∃ (k : ℕ) (Q : Family 2 (3 * (k - 1))) (u : Slot 2 (3 * (k - 1))) (v : ℕ → ℕ),
    3 ≤ k ∧ integral Q ∧ u.1 = 0 ∧ Computable v ∧
    ∃ x : Vec (3 * (k - 1)), (∀ j, ∃ n : ℤ, x j = n) ∧
    ∀ e, let B := put Q u (integer (v e))
         B 0 ^ 2 = B 0 ∧ B 1 ^ (k-1) = 1 ∧
         (halt e ↔ ∃ w : Word 2, w ≠ [] ∧ prod B w = 0) ∧
         (¬ halt e → ∀ w, (prod B w).mulVec x ≠ 0) := by
  sorry

/-- Theorem 10.1 and Table 1. The dimension threshold precedes both m and c. -/
theorem fixedL :
  ∃ D : ℕ, 0 < D ∧ ∀ (d m : ℕ), D ≤ d → 2 ≤ m →
    complete REPred REPred (fun z => shape m d z ∧ L (read z) = 1) strict ∧
    ∀ c : ℚ, admissible m c → fixedHardness m d c := by
  sorry

/-- Theorem B, optimal absolute error. The least error is attained by the midpoint
itself. No requirement that an estimator be correct or halt outside its promise. -/
theorem optimalError :
  ∃ D : ℕ, 0 < D ∧ ∀ (d m : ℕ), D ≤ d → 2 ≤ m →
    let E := ((m : ℝ) - 1) / 2
    IsLeast {e | ∃ g, achieves m d g e} E ∧
      ∃ q : ℕ, rat q = ((m : ℚ) + 1) / 2 ∧ achieves m d (fun _ => Part.some q) E := by
  sorry

/-- §10.1. The variable integer occurs in rational matrices. Fully integral families
with L = 1 have no strict improvement. -/
theorem integralBoundary :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d, integral A →
    (F A < 1 ↔ ∃ w : Word m, w ≠ [] ∧ prod A w = 0) ∧ (L A = 1 → F A = 1) := by
  sorry

/-- Corollary 10.3 and Table 1. The specified rate matters even at two possible levels. -/
theorem twoRatePromises :
  ∀ m : ℕ, 2 ≤ m → ∀ c : ℚ, admissible m c →
    twoClasses (twoValues m c) c ∧
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, twoClasses (fun z => twoValues m c z ∧ z.2.1 = d) c := by
  sorry

end Feedback
end
