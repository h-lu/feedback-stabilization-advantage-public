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
# Feedback rates · Decision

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

/-- The two choices are feedback (true) and one common signal (false). -/
def radius (feedback : Bool) (A : Family m d) := if feedback then F A else L A

/-- All norms on the real vector space, with no smoothness or prescribed shape. -/
def IsNorm (N : Vec d → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
    (∀ c : ℝ, ∀ x, N (c • x) = |c| * N x) ∧ (∀ x y, N (x + y) ≤ N x + N y)

/-- Operator norm induced by N. -/
def op (N : Vec d → ℝ) (P : Mat d) : ℝ :=
  sSup {u | ∃ x, N x = 1 ∧ u = N (P.mulVec x)}

/-- A single finite length bound on all the words covering the sphere. -/
def covers (A : Family m d) (N : Vec d → ℝ) (r : ℝ) (n : ℕ) : Prop :=
  ∀ x, N x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ n ∧
    N ((prod A w).mulVec x) < r ^ w.length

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

/-- Totality in the same numbering. -/
def total (e : ℕ) : Prop := ∀ n, (run e n).Dom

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

/-- One universal block followed by one existential block over a decidable predicate. -/
def piTwo {X : Type} [encX : Primcodable X] (P : X → Prop) : Prop :=
  ∃ R : X × ℕ × ℕ → Prop, ComputablePred R ∧ ∀ x, P x ↔ ∀ i, ∃ j, R (x, i, j)

/-- The complementary arithmetical class. -/
def sigmaTwo {X : Type} [encX : Primcodable X] (P : X → Prop) := piTwo (fun x => ¬ P x)

/-- Both classifications on one and the same promise. -/
def classifications (D : Input → Prop) : Prop :=
  complete piTwo piTwo D equal ∧ complete sigmaTwo sigmaTwo D strict ∧
    ¬ decides D equal ∧ ¬ decides D strict

/-- Integer matrices of the given size with feedback rate one. -/
def integerOne (m d : ℕ) (z : Input) := shape m d z ∧ integral (read z) ∧ F (read z) = 1

/-- The integer slice, its enclosing promise, and an explicit obligation to compile
program indices into this one varying entry. All other data precede the quantifier on e. -/
def oneSlotHierarchy (m d : ℕ) : Prop :=
  classifications (integerOne m d) ∧
  ∃ (A : Family m d) (u : Slot m d), integral A ∧
    (∀ t : ℤ, Function.Injective (put A u t) ∧ F (put A u t) = 1) ∧
    classifications (intSlice A u) ∧
    ∃ (f : ℕ → Input) (v : ℕ → ℕ), Computable f ∧ Computable v ∧ ∀ e,
      presents (put A u (integer (v e))) (f e) ∧ integerOne m d (f e) ∧
      (total e ↔ equal (f e)) ∧ (¬ total e ↔ strict (f e))

/-- Maximum coordinate norm. -/
def supNorm (x : Vec d) := sSup (Set.range fun j => |x j|)

/-- An actual precision program for the supplied open-loop rate. -/
def namesL (z : Input) (e : ℕ) : Prop :=
  ∀ n, ∃ q ∈ run e n, |(rat q : ℝ) - L (read z)| ≤ (2 : ℝ)⁻¹ ^ n

/-- Computable decreasing rational upper bounds with the indicated limit. -/
def upperNames (R : Input → ℝ) : Prop :=
  ∃ g : Input × ℕ → ℕ, Computable g ∧ ∀ z, valid z →
    let a := fun n => (rat (g (z,n)) : ℝ)
    Antitone a ∧ (∀ n, R z ≤ a n) ∧ Tendsto a atTop (𝓝 (R z))

/-- §3. Exact input records cover every advertised family. Validity and integrality
of valid records are decidable. Division uses the represented positive denominator. -/
theorem representation :
  (∀ a : ℤ, ∃ n, integer n = a) ∧ (∀ q : ℚ, ∃ n, rat n = q) ∧
    ComputablePred valid ∧ ComputablePred (fun z => valid z ∧ integral (read z)) ∧
    (∀ z, valid z → rational (read z) ∧ presents (read z) z) ∧
    (∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
      Function.Injective A → rational A → ∃ z, presents A z) ∧
    (∀ (m d : ℕ) (A : Family m d) (z : Input), presents A z →
      F (read z) = F A ∧ L (read z) = L A) := by
  sorry

/-- §3. The sources of the unbounded-history and single-event reductions. -/
theorem programClasses :
  complete REPred REPred (fun _ => True) halt ∧ ¬ ComputablePred halt ∧
    ¬ REPred (fun e => ¬ halt e) ∧ complete piTwo piTwo (fun _ => True) total := by
  sorry

/-- Theorem A. General exact rational input and the rational F = 1 promise. -/
theorem rationalHierarchy :
  classifications valid ∧ classifications (fun z => valid z ∧ F (read z) = 1) ∧
    piTwo (fun z => valid z ∧ equal z) ∧ sigmaTwo (fun z => valid z ∧ strict z) := by
  sorry

/-- Theorem A. Fixed order five and fixed alphabet, or two modes of fixed order.
Section 11 also gives every larger fixed alphabet. -/
theorem integerHierarchy :
  (∃ m : ℕ, 3 ≤ m ∧ oneSlotHierarchy m 5) ∧
  (∃ d : ℕ, 0 < d ∧ oneSlotHierarchy 2 d) ∧
  (∀ m : ℕ, 2 ≤ m → ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D,
    oneSlotHierarchy m d ∧ classifications (shape m d) ∧
    classifications (fun z => shape m d z ∧ F (read z) = 1)) := by
  sorry

/-- §3, (3.1). The bounded search predicate is decidable. The threshold is strictly positive. -/
theorem certificates :
  (∀ d : ℕ, 0 < d → IsNorm (supNorm (d := d))) ∧
  ComputablePred (fun x : Input × ℕ × ℕ =>
    valid x.1 ∧ 0 < rat x.2.1 ∧ covers (read x.1) supNorm (rat x.2.1) x.2.2) ∧
  (∀ z, valid z → (equal z ↔ ∀ r : ℚ, 0 < r → ∀ n ≥ 1, covers (read z) supNorm r n →
    ∃ w, w ≠ [] ∧ op supNorm (prod (read z) w) < (r : ℝ) ^ w.length)) ∧
  upperNames (fun z => F (read z)) ∧ upperNames (fun z => L (read z)) := by
  sorry

/-- §3. Two uniform strict upper tests and a semidecision given a name for L. -/
theorem rateSearches :
  (∀ feedback : Bool, REPred (fun x : Input × ℕ =>
    valid x.1 ∧ radius feedback (read x.1) < (rat x.2 : ℝ))) ∧
  onDomain REPred (fun x : Input × ℕ => valid x.1 ∧ namesL x.1 x.2)
    (fun x => strict x.1) := by
  sorry

/-- §3.3. A fixed positive rational separation makes equality semidecidable at F = 1. -/
theorem separatedEquality :
  onDomain REPred (fun x : Input × ℕ => valid x.1 ∧ 0 < rat x.2 ∧ F (read x.1) = 1 ∧
    (L (read x.1) = 1 ∨ 1 + (rat x.2 : ℝ) ≤ L (read x.1))) (fun x => equal x.1) := by
  sorry

end Feedback
end
