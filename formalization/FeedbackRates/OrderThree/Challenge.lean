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
# Feedback rates · OrderThree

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

/-- Strictly positive and strictly negative values must both occur. -/
def bothSigns (S : Set ℝ) := (∃ x ∈ S, x < 0) ∧ (∃ y ∈ S, 0 < y)

/-- First line of (7.8) for an ordered upper triangular pair. -/
def crossing (A : Family 2 2) :=
  |A 0 0 0| > max |A 1 0 0| |A 0 1 1| ∧ |A 1 1 1| > max |A 0 1 1| |A 1 0 0|

/-- Ratio of zeros to ones at the critical crossing. -/
def nu (a b : ℝ) := Real.log (1/b) / Real.log a

/-- The middle multiplier is strictly below the two exterior rates. -/
def seriesData (a b r s : ℝ) :=
  1 < a ∧ 0 < b ∧ b < 1 ∧ 0 < r ∧ 0 < s ∧ r ≠ a ∧ s * r ^ nu a b < 1

/-- Values P(n) at interpolation knots a^n. The r = 1 case has a different limit. -/
def knot (r s : ℝ) (n : ℕ) := if r = 1 then (1-s) * n else r ^ n

/-- The interpolant evaluated at b^(-j), affine in its argument between knots. -/
def atKnot (a b r s : ℝ) (j : ℕ) :=
  let n := ⌊(j : ℝ) * nu a b⌋₊
  knot r s n + (knot r s (n+1) - knot r s n) / (a-1) * ((b ^ j)⁻¹ / a ^ n - 1)

/-- The j+1 summand of (7.12). -/
def summand (a b r s : ℝ) (j : ℕ) := s ^ j * atKnot a b r s (j+1)

/-- Endpoint from evenly spaced zeros. Convergence is an explicit obligation. -/
def star (a b r s : ℝ) := ∑' j, summand a b r s j

/-- Endpoint from collecting the zeros into one run. -/
def otherEnd (a r s : ℝ) : EReal :=
  if r = 1 then 0 else if r < a ∧ s < 1 then ↑(1 / (1 - s)) else ⊤

/-- Only finite M between the two endpoints, in either order. -/
def interval (a b r s : ℝ) : Set ℝ :=
  {v | let x : EReal := ↑(star a b r s)
       let y := otherEnd a r s
       min x y ≤ (v : EReal) ∧ (v : EReal) ≤ max x y}

/-- Retain the exterior entries of the upper triangular pair. -/
def exterior (A : Family 2 3) : Family 2 2 := fun i =>
  !![A i 0 0, A i 0 2; 0, A i 2 2]

/-- The two maps (7.11), after division of each mode by its last diagonal entry. -/
def chart (a b r s c d' u v : ℝ) : Family 2 3 :=
  duo !![a,0,0; 0,r,c; 0,0,1] !![b,u,v; 0,s,d'; 0,0,1]

/-- Reverse coordinates after transposing and exchanging letters. -/
def reversePair (A : Family 2 3) : Family 2 3 :=
  fun i => let P := A (1-i)
           !![P 2 2, P 1 2, P 0 2; P 2 1, P 1 1, P 0 1; P 2 0, P 1 0, P 0 0]

/-- The exceptional repeated diagonal is removed before normalizing the chart. -/
def oriented (A : Family 2 3) :=
  if A 0 1 1 = A 0 0 0 then reversePair A else A

/-- An invertible upper triangular change to (7.11), including the chosen translation. -/
def inChart (A : Family 2 3) (a b r s c d' u v : ℝ) :=
  seriesData a b r s ∧ (if r = 1 then d' = 0 else c = 0) ∧
    ∃ P : Mat 3, P.det ≠ 0 ∧ (∀ i j, j < i → P i j = 0) ∧
      ∀ i, P * A i = A i 2 2 • (chart a b r s c d' u v i * P)

/-- The two strict sign tests on the finite part of I. -/
def chartGain (a b r s c d' u v : ℝ) :=
  let h := if r = 1 then c else d'
  bothSigns ((fun M => v + u*h*M) '' interval a b r s)

/-- Exact fractions a,b,r,s in this order. -/
abbrev SeriesInput := ℕ × ℕ × ℕ × ℕ

/-- Input promise for the finite mechanical endpoint. -/
def seriesPromise (x : SeriesInput) :=
  seriesData (rat x.1) (rat x.2.1) (rat x.2.2.1) (rat x.2.2.2)

/-- The finite endpoint as a function on exact input records. -/
def finiteEnd (x : SeriesInput) :=
  star (rat x.1) (rat x.2.1) (rat x.2.2.1) (rat x.2.2.2)

/-- Theorem 7.7, Steps 1–4. Only the outer crossing can give strict improvement.
The chart exists after the specified reversal and every such chart gives the sign test. -/
theorem threeChart :
  ∀ A : Family 2 3, positiveTri A →
    (F A < L A → critical A 0 2 ∧ ∃ σ : Equiv.Perm (Fin 2), crossing (exterior (A ∘ σ))) ∧
    (crossing (exterior A) →
      let a := A 0 0 0 / A 0 2 2
      let b := A 1 0 0 / A 1 2 2
      let r := A 0 1 1 / A 0 2 2
      let s := A 1 1 1 / A 1 2 2
      (1 ≤ s * r ^ nu a b → F A = L A) ∧
      (s * r ^ nu a b < 1 →
        (∃ a' b' r' s' c d' u v, inChart (oriented A) a' b' r' s' c d' u v) ∧
        ∀ a' b' r' s' c d' u v, inChart (oriented A) a' b' r' s' c d' u v →
          (F A < L A ↔ chartGain a' b' r' s' c d' u v))) := by
  sorry

/-- (7.12), Step 5 and Lemma C.1. The interpolated series converges for real data.
For rational data an irrational frequency makes the finite endpoint irrational. -/
theorem seriesArithmetic :
  (∀ a b r s : ℝ, seriesData a b r s → Summable (summand a b r s)) ∧
  (∀ a b r s : ℚ, seriesData a b r s →
    (Irrational (nu a b) → Irrational (star a b r s)) ∧
    (¬ Irrational (nu a b) → ∃ q : ℚ, star a b r s = q) ∧
    (otherEnd a r s = ⊤ ∨ ∃ q : ℚ, otherEnd a r s = ↑(q : ℝ))) := by
  sorry

/-- Example 7.8. A fixed translation in the first family and the unshifted
second chart, the values in (7.12), and both strict intervals for real z. -/
theorem chartExamples :
  (∀ z : ℝ,
    let A := duo !![2,0,0; 0,1/4,1/2; 0,0,1/2] !![1/2,-8,z; 0,1/4,0; 0,0,2]
    let P : Mat 3 := !![1,0,0; 0,1,-2; 0,0,1]
    let y₀ (y : ℝ) := ((A 0).mulVec ![0,y,1]) 1 / A 0 2 2
    let U := chart 4 (1/4) (1/2) (1/8) 0 (-7/4) (-4) (z/2 - 8)
    let D (M : ℝ) := U 1 0 2 + U 1 0 1 * U 1 1 2 * M
    (∀ y, y₀ y = y/2 + 1) ∧ y₀ 2 = 2 ∧
    (∀ t y : ℝ, P.mulVec ![t,y,1] = ![t,y-2,1]) ∧ P.det ≠ 0 ∧
    (∀ i, P * A i = A i 2 2 • (U i * P)) ∧
    inChart A 4 (1/4) (1/2) (1/8) 0 (-7/4) (-4) (z/2 - 8) ∧
    star 4 (1/4) (1/2) (1/8) = 8/15 ∧ otherEnd 4 (1/2) (1/8) = ↑(8/7 : ℝ) ∧
    (∀ M, D M = z/2 - 8 + 7*M) ∧
    (F A < L A ↔ bothSigns (D '' interval 4 (1/4) (1/2) (1/8))) ∧
    (F A < L A ↔ z ∈ Ioo 0 (128/15))) ∧
  let x := star 4 (1/3) (1/3) (1/12) / 3
  Irrational x ∧ x < 4/11 ∧ ∀ z : ℝ,
    let A := duo !![4,0,0; 0,1/3,0; 0,0,1] !![1,-1,z; 0,1/4,1; 0,0,3]
    let U := chart 4 (1/3) (1/3) (1/12) 0 (1/3) (-1/3) (z/3)
    let D (M : ℝ) := U 1 0 2 + U 1 0 1 * U 1 1 2 * M
    (∀ i, A i = A i 2 2 • U i) ∧
    inChart A 4 (1/3) (1/3) (1/12) 0 (1/3) (-1/3) (z/3) ∧
    nu 4 (1/3) = Real.log 3 / Real.log 4 ∧ (∀ M, D M = z/3 - M/9) ∧
    otherEnd 4 (1/3) (1/12) = ↑(12/11 : ℝ) ∧
    atKnot 4 (1/3) (1/3) (1/12) 1 < 1 ∧ star 4 (1/3) (1/3) (1/12) < 12/11 ∧
    (F A < L A ↔ bothSigns (D '' interval 4 (1/3) (1/3) (1/12))) ∧
    (F A < L A ↔ z ∈ Ioo x (4/11)) := by
  sorry

/-- Theorem 7.7, Step 5. The series is computable on its promise, including
when r = 1. Comparison to an arbitrary rational distinguishes all three answers. -/
theorem endpointAlgorithm :
  approximable seriesPromise finiteEnd ∧
  decides seriesPromise (fun x => Irrational (nu (rat x.1) (rat x.2.1))) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 < rat x.2) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 = rat x.2) := by
  sorry

end Feedback
end
