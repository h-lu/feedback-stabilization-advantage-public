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
# Feedback rates · Changes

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

/-- A signed integer in redundant, total natural-number notation. -/
def integer (n : ℕ) : ℤ := (n.unpair.1 : ℤ) - n.unpair.2

/-- Exact fraction. The denominator is stored one less than its positive value. -/
def rat (n : ℕ) : ℚ := (integer n.unpair.1 : ℚ) / ((n.unpair.2 : ℚ) + 1)

/-- Many-one hardness, including totality, effectiveness and promise preservation. -/
def hard {X : Type} [encX : Primcodable X] (C : (ℕ → Prop) → Prop) (D P : X → Prop) : Prop :=
  ∀ S, C S → ∃ f : ℕ → X, Computable f ∧ ∀ n, D (f n) ∧ (S n ↔ P (f n))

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

/-- Equality on a rational record. -/
def equal (z : Input) := F (read z) = L (read z)

/-- Strict improvement on a rational record. -/
def strict (z : Input) := F (read z) < L (read z)

/-- A specified exact number of modes and a specified dimension. -/
def shape (m d : ℕ) (z : Input) := valid z ∧ z.1 = m ∧ z.2.1 = d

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

/-- Rational inequalities specify the floor of log base γ of b/a, exactly at powers too. -/
def levelCount (a b γ : ℚ) (k : ℕ) := a * γ ^ k ≤ b ∧ b < a * γ ^ (k+1)

/-- The full promise (10.2) with unrestricted dimension. -/
def separated (m : ℕ) (a b γ : ℚ) (z : Input) :=
  valid z ∧ z.1 = m ∧ (a : ℝ) ≤ F (read z) ∧ F (read z) ≤ L (read z) ∧
  L (read z) ≤ (b : ℝ) ∧ (equal z ∨ (γ : ℝ) * F (read z) ≤ L (read z))

/-- One fixed mode index may carry all the input dependence. Levels vary on the finite grid. -/
def gridSlice (A : Family m d) (i : Fin m) (a b γ : ℚ) (k : ℕ) (z : Input) :=
  separated m a b γ z ∧ shape m d z ∧
  (∀ l : Fin m, l ≠ i → ∀ j h : Fin d, entry z l.val j.val h.val = A l j h) ∧
  (∃ s ≤ k, F (read z) = ↑(a * γ ^ s)) ∧ (∃ s ≤ k, L (read z) = ↑(a * γ ^ s))

/-- The ith change lowers F on odd steps and L on even steps. -/
def respond (a γ : ℚ) (k i : ℕ) (z : Input) : Prop :=
  F (read z) = ↑(a * γ ^ (k - (i+1)/2)) ∧ L (read z) = ↑(a * γ ^ (k - i/2))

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
  sorry

/-- §10.2. The threshold count is uniformly computable from fractions, including
the case where b/a is an exact power. No real logarithm oracle is supplied. -/
theorem countLevels :
  ∃ f : ℕ × ℕ × ℕ → ℕ, Computable f ∧ ∀ i j h,
    let a := rat i
    let b := rat j
    let γ := rat h
    0 < a → a ≤ b → 1 < γ → ∀ n, levelCount a b γ n ↔ n = f (i,j,h) := by
  sorry

/-- §10.2. No gain at k = 0 or γ ≥ m. Each higher threshold uses one strict
and one weak comparison. -/
theorem thresholds :
  ∀ m : ℕ, 2 ≤ m → ∀ a b γ : ℚ, 0 < a → a ≤ b → 1 < γ →
    ∀ k : ℕ, levelCount a b γ k → ∀ z, separated m a b γ z →
      ((k = 0 ∨ (m : ℚ) ≤ γ) → equal z) ∧
      (strict z ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
        F (read z) < ↑(a * γ ^ j) ∧ ↑(a * γ ^ j) ≤ L (read z)) := by
  sorry

/-- §10.2. Strictness of the hierarchy and the difference characterization at level two. -/
theorem changeHierarchy :
  (∀ n : ℕ, 1 ≤ n → ∃ S, nCE n S ∧ ¬ nCE (n-1) S) ∧
  ∀ S : ℕ → Prop, nCE 2 S ↔ ∃ U V, REPred U ∧ REPred V ∧ (∀ x, S x ↔ U x ∧ ¬ V x) := by
  sorry

end Feedback
end
