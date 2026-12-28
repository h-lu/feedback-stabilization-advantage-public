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
# Feedback rates · Arithmetic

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

/-- Every mode is invertible. -/
def regular (A : Family m d) : Prop := ∀ i, (A i).det ≠ 0

/-- Determinants may have either sign. -/
def unimod (A : Family m d) : Prop := ∀ i, |(A i).det| = 1

/-- A and all scalar coordinates share the same letter at each step. -/
def extend (A : Family m d) (r : Fin m → Fin k → ℝ) : Family m (d + k) :=
  fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (A i) 0 0 (Matrix.diagonal (r i)))

/-- A signed integer in redundant, total natural-number notation. -/
def integer (n : ℕ) : ℤ := (n.unpair.1 : ℤ) - n.unpair.2

/-- Exact fraction. The denominator is stored one less than its positive value. -/
def rat (n : ℕ) : ℚ := (integer n.unpair.1 : ℚ) / ((n.unpair.2 : ℚ) + 1)

/-- A partial recursive Boolean program deciding P wherever D holds. -/
def decides {X : Type} [encX : Primcodable X] (D P : X → Prop) : Prop :=
  ∃ g : X →. Bool, Partrec g ∧ ∀ x, D x → ∃ b ∈ g x, (b = true ↔ P x)

/-- The finite input stores m, d and m*d*d exact fractions in mode-major, row-major order. -/
abbrev Input := ℕ × ℕ × List ℕ

/-- Entry lookup. The padding value is immaterial on valid inputs. -/
def entry (z : Input) (i j l : ℕ) : ℝ :=
  rat (z.2.2[((i * z.2.1 + j) * z.2.1 + l)]?.getD 0)

/-- A rational pair in the indicated size, allowing repeated letters. -/
def pairData (d : ℕ) (z : Input) := z.1 = 2 ∧ z.2.1 = d ∧ z.2.2.length = 2*d*d

/-- Read a pair from a record of the indicated size. -/
def pairAt (d : ℕ) (z : Input) : Family 2 d :=
  fun i => Matrix.of fun j l => entry z i.val j.val l.val

/-- The supplied planar blocks, before any change of coordinates. -/
def plane (z : Input) := pairAt 2 z

/-- Exact records for two invertible planar modes. -/
def invPair (z : Input) := pairData 2 z ∧ regular (plane z)

/-- Strict improvement for the original planar input. -/
def planeStrict (z : Input) := F (plane z) < L (plane z)

/-- The planar record and a list giving one pair of exact multipliers per scalar. -/
abbrev BlockInput := Input × List (ℕ × ℕ)

/-- Read both letters of every scalar coordinate. -/
def extras (x : BlockInput) (i : Fin 2) (j : Fin x.2.length) : ℝ :=
  if i = 0 then ↑(rat (x.2.get j).1) else ↑(rat (x.2.get j).2)

/-- At least one scalar. No normalized contraction promise. -/
def blockData (x : BlockInput) :=
  invPair x.1 ∧ 0 < x.2.length ∧ ∀ i j, 0 < extras x i j

/-- Strict gain when exactly the same signal acts on every block. -/
def blockStrict (x : BlockInput) :=
  let A := extend (plane x.1) (extras x)
  F A < L A

/-- An invariant real line, without choosing a triangularizing basis. -/
def commonLine (A : Family 2 2) :=
  ∃ x : Vec 2, x ≠ 0 ∧ ∀ i, ∃ c : ℝ, (A i).mulVec x = c • x

/-- Four exact fractions x,y,u,v, in that order. -/
abbrev Query := ℕ × ℕ × ℕ × ℕ

/-- All four numbers in (7.10) are greater than one. -/
def queryData (q : Query) :=
  1 < rat q.1 ∧ 1 < rat q.2.1 ∧ 1 < rat q.2.2.1 ∧ 1 < rat q.2.2.2

/-- The strict logarithm-ratio comparison (7.10). -/
def lessLog (q : Query) :=
  Real.log (rat q.2.2.1) / Real.log (rat q.1) < Real.log (rat q.2.2.2) / Real.log (rat q.2.1)

/-- The planar invariant-line promise with a positive list of extra scalar pairs. -/
def lineData (x : BlockInput) := blockData x ∧ commonLine (plane x.1)

/-- Proposition 7.4. A computable list of at most k queries, or immediate rejection.
A single scalar and determinant modulus one suffice in the reverse direction. -/
theorem logReductions :
  (∃ f : BlockInput → Option (List Query), Computable f ∧ ∀ x, lineData x →
    match f x with
    | none => ¬ blockStrict x
    | some qs => qs.length ≤ x.2.length ∧ (∀ q ∈ qs, queryData q) ∧
        (blockStrict x ↔ ∀ q ∈ qs, lessLog q)) ∧
  ∃ g : Query → BlockInput, Computable g ∧ ∀ q, queryData q →
    lineData (g q) ∧ (g q).2.length = 1 ∧ unimod (plane (g q).1) ∧
      (lessLog q ↔ blockStrict (g q)) := by
  sorry

/-- Corollary 7.5. The arithmetic rigidity needed for exact tie detection.
Four exponentials is a proof dependency, with no extra assumption here. -/
theorem logRigidity :
  ∀ x y u v : ℚ, 1 < x → 1 < y → 1 < u → 1 < v →
    Real.log u / Real.log x = Real.log v / Real.log y →
    Irrational (Real.log u / Real.log x) → ∃ q : ℚ, Real.log x / Real.log y = q := by
  sorry

/-- Corollary 7.5. Exact decisions for the planar and augmented invariant-line classes. -/
theorem lineAlgorithm :
  decides queryData lessLog ∧
  decides queryData (fun q => Real.log (rat q.2.2.1) / Real.log (rat q.1) =
    Real.log (rat q.2.2.2) / Real.log (rat q.2.1)) ∧
  decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict ∧
  decides lineData blockStrict ∧
  decides lineData (fun x => F (extend (plane x.1) (extras x)) = L (extend (plane x.1) (extras x))) := by
  sorry

end Feedback
end
