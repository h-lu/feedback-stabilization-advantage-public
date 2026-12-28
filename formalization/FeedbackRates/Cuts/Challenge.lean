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
# Feedback rates · Cuts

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

/-- Operator norm induced by N. -/
def op (N : Vec d → ℝ) (P : Mat d) : ℝ :=
  sSup {u | ∃ x, N x = 1 ∧ u = N (P.mulVec x)}

/-- Every mode is invertible. -/
def regular (A : Family m d) : Prop := ∀ i, (A i).det ≠ 0

/-- Determinants may have either sign. -/
def unimod (A : Family m d) : Prop := ∀ i, |(A i).det| = 1

/-- Multiplying each letter by the exponential of its own cost. -/
def scale (A : Family m d) (c : Fin m → ℝ) : Family m d :=
  fun i => Real.exp (c i) • A i

/-- Half the log determinant modulus of each mode. -/
def costs (A : Family m 2) (i : Fin m) := Real.log |(A i).det| / 2

/-- Remove the determinant scale of each invertible planar mode. -/
def normal (A : Family m 2) := scale A (fun i => -costs A i)

/-- Total cost, counting multiplicities. -/
def cost (c : Fin m → ℝ) (w : Word m) : ℝ := (w.map c).sum

/-- Log Euclidean operator norm of a normalized product. -/
def distortion (B : Family m 2) (w : Word m) := Real.log (op eucl (prod B w))

/-- Log length in one unit direction. -/
def directional (B : Family m 2) (x : Vec 2) (w : Word m) :=
  Real.log (eucl ((prod B w).mulVec x))

/-- H in (5.1). The supremum is the decreasing-epsilon limit.
The infimum of an empty set in the extended reals is positive infinity. -/
def H (B : Family m 2) (c : Fin m → ℝ) : EReal :=
  ⨆ ε : {a : ℝ // 0 < a}, sInf {v : EReal | ∃ w : Word m,
    w ≠ [] ∧ distortion B w ≤ ε.val * w.length ∧ v = ↑(cost c w / w.length)}

/-- Directional infimum over words that contract this normalized direction. -/
def Kdir (B : Family m 2) (c : Fin m → ℝ) (x : Vec 2) : EReal :=
  sInf {v : EReal | ∃ w : Word m, w ≠ [] ∧ directional B x w < 0 ∧
    v = ↑((cost c w + directional B x w) / w.length)}

/-- K in (5.1), including the possibility of positive infinity. -/
def K (B : Family m 2) (c : Fin m → ℝ) : EReal :=
  sSup (Kdir B c '' {x | eucl x = 1})

/-- A and all scalar coordinates share the same letter at each step. -/
def extend (A : Family m d) (r : Fin m → Fin k → ℝ) : Family m (d + k) :=
  fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (A i) 0 0 (Matrix.diagonal (r i)))

/-- Proportion of ones in a binary word. -/
def frequency (w : Word 2) : ℝ := (w.count 1 : ℝ) / w.length

/-- All limiting frequencies along asymptotically undistorted words. -/
def balanced (B : Family 2 2) : Set ℝ :=
  {p | ∃ w : ℕ → Word 2, (∀ j, w j ≠ []) ∧ Tendsto (fun j => (w j).length) atTop atTop ∧
    Tendsto (fun j => distortion B (w j) / (w j).length) atTop (𝓝 0) ∧
    Tendsto (fun j => frequency (w j)) atTop (𝓝 p)}

/-- A signed integer in redundant, total natural-number notation. -/
def integer (n : ℕ) : ℤ := (n.unpair.1 : ℤ) - n.unpair.2

/-- Exact fraction. The denominator is stored one less than its positive value. -/
def rat (n : ℕ) : ℚ := (integer n.unpair.1 : ℚ) / ((n.unpair.2 : ℚ) + 1)

/-- All precision requests n require a rational within 2^(-n), with termination on the promise. -/
def approximable {X : Type} [encX : Primcodable X] (D : X → Prop) (v : X → ℝ) : Prop :=
  ∃ g : X × ℕ →. ℕ, Partrec g ∧
    ∀ x, D x → ∀ n : ℕ, ∃ q ∈ g (x, n), |(rat q : ℝ) - v x| ≤ (2 : ℝ)⁻¹ ^ n

/-- P agrees on D with a predicate from the indicated class. -/
def onDomain {X : Type} (C : (X → Prop) → Prop) (D P : X → Prop) : Prop :=
  ∃ Q, C Q ∧ ∀ x, D x → (Q x ↔ P x)

/-- The standard partial recursive numbering. -/
def run (e n : ℕ) := Nat.Partrec.Code.eval (Nat.Partrec.Code.ofNatCode e) n

/-- The finite input stores m, d and m*d*d exact fractions in mode-major, row-major order. -/
abbrev Input := ℕ × ℕ × List ℕ

/-- Entry lookup. The padding value is immaterial on valid inputs. -/
def entry (z : Input) (i j l : ℕ) : ℝ :=
  rat (z.2.2[((i * z.2.1 + j) * z.2.1 + l)]?.getD 0)

/-- Rational polynomial, constant coefficient first, and rational isolating endpoints. -/
abbrev RootSpec := List ℕ × ℕ × ℕ

/-- Real roots in the specified open interval. -/
def isolated (a : RootSpec) : Set ℝ :=
  {x | x ∈ Ioo (rat a.2.1 : ℝ) (rat a.2.2) ∧
    a.1.foldr (fun q v => (rat q : ℝ) + x*v) 0 = 0}

/-- For each letter give four real algebraic entries in row order and a cost program. -/
abbrev CostInput := List (List RootSpec × ℕ)

/-- Each entry has exactly one root. Each letter is planar. -/
def algebraicData (z : CostInput) :=
  0 < z.length ∧ ∀ t ∈ z, t.1.length = 4 ∧ ∀ p ∈ t.1, ∃! x, x ∈ isolated p

/-- Algebraic entries on the isolating-interval promise. -/
def algPairOfRows (z : CostInput) : Family z.length 2 :=
  fun i => Matrix.of fun j l =>
    sInf (isolated (((z.get i).1[2*j.val+l.val]?).getD ([],0,0)))

/-- Program indices for arbitrary computable real costs. -/
def supplies (z : CostInput) (c : Fin z.length → ℝ) :=
  ∀ i n, ∃ v ∈ run (z.get i).2 n, |(rat v : ℝ) - c i| ≤ (2 : ℝ)⁻¹ ^ n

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

/-- One scalar with a common positive multiplier. -/
def commonData (x : BlockInput) :=
  blockData x ∧ x.2.length = 1 ∧ ∀ j, extras x 0 j = extras x 1 j

/-- Rational invertible pairs for which the normalized feedback rate is below one. -/
def contracted (z : Input) := invPair z ∧ F (normal (plane z)) < 1

/-- Uniform precision algorithm on the promise for the left endpoint. -/
def computesLeft := approximable contracted (fun z => sInf (balanced (normal (plane z))))

/-- Proposition 6.4. Computability of the left endpoint on the contracting promise
is equivalent to either semidecision without that promise. The last implication covers
all rational planar pairs, including singular ones. -/
theorem cuts :
  (computesLeft ↔ onDomain REPred blockData blockStrict) ∧
  (computesLeft ↔ onDomain REPred commonData blockStrict) ∧
  ((computesLeft ∨ onDomain REPred blockData blockStrict ∨ onDomain REPred commonData blockStrict) →
    onDomain REPred (pairData 2) planeStrict) := by
  sorry

/-- §11. For equal costs there is no endpoint test. Scaling restores the original
pair in either order of costs. Singular pairs have equality. -/
theorem equalCosts :
  ∀ A : Family 2 2, (¬ regular A → F A = L A) ∧ (regular A →
    unimod (normal A) ∧ scale (normal A) (costs A) = A ∧
    (F A < L A → F (normal A) < 1) ∧
    (costs A 0 = costs A 1 → (F A < L A ↔ F (normal A) < 1))) := by
  sorry

/-- §11. Unequal ordered costs. Only the normalized feedback promise is made.
Both tests yield upper cuts, without assuming a two-sided algorithm for the endpoint. -/
theorem remainingTest :
  (∀ A : Family 2 2, regular A → costs A 0 < costs A 1 → F (normal A) < 1 →
    let B := normal A
    let c := ![0, costs A 1 - costs A 0]
    H B c = ↑((costs A 1 - costs A 0) * sInf (balanced B)) ∧
    (F A < L A ↔ K B c < H B c)) ∧
  ∀ useH : Bool, onDomain REPred
    (fun x : Input × ℕ => contracted x.1 ∧ costs (plane x.1) 0 < costs (plane x.1) 1 ∧
      0 < rat x.2)
    (fun x =>
      let A := plane x.1
      let c := ![0, costs A 1 - costs A 0]
      (if useH then H (normal A) c else K (normal A) c) < ↑(Real.log (rat x.2))) := by
  sorry

/-- §5.1. Algebraic entries suffice to search for a strict contraction certificate.
Given programs for the costs, the same promise admits decreasing rational upper
approximations to H. No algebraic or real-valued decision oracle is postulated. -/
theorem effectivePenalty :
  let D := fun z => algebraicData z ∧ unimod (algPairOfRows z) ∧ F (algPairOfRows z) < 1
  (∃ f : CostInput →. ℕ × ℕ, Partrec f ∧ ∀ z, D z → ∃ r ∈ f z,
    0 < rat r.1 ∧ rat r.1 < 1 ∧ ∀ x, eucl x = 1 → ∃ w : Word z.length,
      w ≠ [] ∧ w.length ≤ r.2 ∧ eucl ((prod (algPairOfRows z) w).mulVec x) ≤ rat r.1) ∧
  ∃ g : CostInput × ℕ →. ℕ, Partrec g ∧ ∀ z, D z → ∀ c, supplies z c →
    ∃ (a : ℕ → ℕ) (h : ℝ), H (algPairOfRows z) c = ↑h ∧
      (∀ n, a n ∈ g (z,n) ∧ h ≤ rat (a n)) ∧ Antitone (fun n => rat (a n)) ∧
      Tendsto (fun n => (rat (a n) : ℝ)) atTop (𝓝 h) := by
  sorry

end Feedback
end
