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
# Feedback rates · Blocks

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

/-- Operator norm induced by N. -/
def op (N : Vec d → ℝ) (P : Mat d) : ℝ :=
  sSup {u | ∃ x, N x = 1 ∧ u = N (P.mulVec x)}

/-- Every mode is invertible. -/
def regular (A : Family m d) : Prop := ∀ i, (A i).det ≠ 0

/-- Determinants may have either sign. -/
def unimod (A : Family m d) : Prop := ∀ i, |(A i).det| = 1

/-- Family obtained by selecting two modes in a specified order. -/
def duo (P Q : Mat d) : Family 2 d := ![P, Q]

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

/-- H in (5.1). The supremum is the decreasing-epsilon limit.
The infimum of an empty set in the extended reals is positive infinity. -/
def H (B : Family m 2) (c : Fin m → ℝ) : EReal :=
  ⨆ ε : {a : ℝ // 0 < a}, sInf {v : EReal | ∃ w : Word m,
    w ≠ [] ∧ distortion B w ≤ ε.val * w.length ∧ v = ↑(cost c w / w.length)}

/-- A and all scalar coordinates share the same letter at each step. -/
def extend (A : Family m d) (r : Fin m → Fin k → ℝ) : Family m (d + k) :=
  fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (A i) 0 0 (Matrix.diagonal (r i)))

/-- A probability vector written as the main block weight and k scalar weights. -/
abbrev Weight (k : ℕ) := ℝ × (Fin k → ℝ)

/-- The closed probability simplex, including every face. -/
def simplex (k : ℕ) : Set (Weight k) :=
  {θ | 0 ≤ θ.1 ∧ (∀ j, 0 ≤ θ.2 j) ∧ θ.1 + ∑ j, θ.2 j = 1}

/-- Average of scalar log costs for one mode, without dividing by the main weight. -/
def scalarCost (r : Fin m → Fin k → ℝ) (θ : Weight k) (i : Fin m) : ℝ :=
  ∑ j, θ.2 j * Real.log (r i j)

/-- Extended logarithm of a nonnegative rate. In particular zero goes to minus infinity. -/
def logRate (r : ℝ) : EReal := if r = 0 then ⊥ else ↑(Real.log r)

/-- Weighted objective of Theorem 6.1. At zero main weight the main block drops out. -/
def objective (feedback : Bool) (A : Family m d) (r : Fin m → Fin k → ℝ)
    (θ : Weight k) : EReal :=
  if 0 < θ.1 then
    (θ.1 : EReal) * logRate (radius feedback (scale A (fun i => scalarCost r θ i / θ.1)))
  else ↑(sInf (Set.range (scalarCost r θ)))

/-- Proportion of ones in a binary word. -/
def frequency (w : Word 2) : ℝ := (w.count 1 : ℝ) / w.length

/-- All limiting frequencies along asymptotically undistorted words. -/
def balanced (B : Family 2 2) : Set ℝ :=
  {p | ∃ w : ℕ → Word 2, (∀ j, w j ≠ []) ∧ Tendsto (fun j => (w j).length) atTop atTop ∧
    Tendsto (fun j => distortion B (w j) / (w j).length) atTop (𝓝 0) ∧
    Tendsto (fun j => frequency (w j)) atTop (𝓝 p)}

/-- Linear interpolation at frequency p. -/
def avg (u : Fin 2 → ℝ) (p : ℝ) := (1 - p) * u 0 + p * u 1

/-- Strictly ordered or coincident endpoints of the full closed interval. -/
def endpoints (B : Family 2 2) (lo hi : ℝ) : Prop :=
  0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ balanced B = Icc lo hi

/-- T in (6.2b), the smaller of the two aggregate endpoint costs. -/
def envelope (A : Family 2 2) (r : Fin 2 → Fin k → ℝ) (lo hi : ℝ) (θ : Weight k) :=
  let line := fun i => θ.1 * costs A i + scalarCost r θ i
  min (avg line lo) (avg line hi)

/-- All weight assigned to the plane. -/
def vertex (k : ℕ) : Weight k := (1, 0)

/-- The face opposite the plane vertex. -/
def face (k : ℕ) := {θ ∈ simplex k | θ.1 = 0}

/-- Theorem 6.1. Arbitrary main matrices, all finite numbers of positive scalar blocks,
attainment for each radius, including a main block of rate zero. -/
theorem blockDual :
  ∀ (m d k : ℕ), 0 < m → 0 < d → 0 < k →
    ∀ (A : Family m d) (r : Fin m → Fin k → ℝ), (∀ i j, 0 < r i j) →
      ∀ feedback : Bool, IsGreatest (objective feedback A r '' simplex k)
        (logRate (radius feedback (extend A r))) := by
  sorry

/-- §6.1, (6.1′). Signs are irrelevant, a column containing a zero may be dropped,
and adjoining a common positive scalar takes the maximum. -/
theorem scalarRules :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (feedback : Bool),
    (∀ (k : ℕ) (r : Fin m → Fin k → ℝ),
      radius feedback (extend A r) = radius feedback (extend A (fun i j => |r i j|))) ∧
    (∀ (r : Fin m → ℝ), (∃ i, r i = 0) →
      radius feedback (extend A (fun i (_ : Fin 1) => r i)) = radius feedback A) ∧
    ∀ s : ℝ, 0 < s →
      radius feedback (extend A (fun _ (_ : Fin 1) => s)) = max (radius feedback A) s := by
  sorry

/-- §6.1. Equality for every positive reweighting passes to every such extension. -/
theorem scalarEquality :
  ∀ (m d k : ℕ), 0 < m → 0 < d → 0 < k →
    ∀ (A : Family m d) (r : Fin m → Fin k → ℝ), (∀ i j, 0 < r i j) →
    (∀ c, F (scale A c) = L (scale A c)) → F (extend A r) = L (extend A r) := by
  sorry

/-- §6.1. A singular planar mode forces equality with any number of scalar coordinates. -/
theorem singularBlocks :
  ∀ (m k : ℕ), 0 < m → ∀ (A : Family m 2) (r : Fin m → Fin k → ℝ),
    ¬ regular A → F (extend A r) = L (extend A r) := by
  sorry

/-- §6.2, (6.2a). A single pair of endpoints works for every choice of costs. -/
theorem endpointInterval :
  ∀ B : Family 2 2, unimod B → F B < 1 →
    ∃ lo hi, endpoints B lo hi ∧ ∀ c, H B c = ↑(min (avg c lo) (avg c hi)) := by
  sorry

/-- Theorem 6.2. The face test is strict and the extra vertex test uses the original pair. -/
theorem splitTest :
  ∀ k : ℕ, 0 < k → ∀ (A : Family 2 2) (r : Fin 2 → Fin k → ℝ),
    regular A → (∀ i j, 0 < r i j) →
    let B := normal A
    let D := extend A r
    (1 ≤ F B → F D = L D) ∧
    (F B < 1 → ∃ lo hi V V₀ : ℝ, endpoints B lo hi ∧
      let T := envelope A r lo hi
      IsGreatest (T '' simplex k) V ∧ IsGreatest (T '' face k) V₀ ∧
      (F D < L D ↔ V₀ < V ∧ (T (vertex k) < V ∨ F A < L A)) ∧
      (F D < L D → Real.log (L D) = V)) := by
  sorry

/-- Example 6.3 and Figure 1. The actual envelope on the full simplex, its
maximizing plane weight, all three plotted peaks, and the two rate regimes. -/
theorem splitExample :
  let B := duo !![4/5, -3/5; 3/5, 4/5] !![0, -2; 1/2, 0]
  let A := duo (B 0) ((4 : ℝ) • B 1)
  let r (z : ℝ) (i : Fin 2) (_ : Fin 1) := if i = 0 then 4 else (4 : ℝ) ^ z
  let weight (t : ℝ) : Weight 1 := (t, fun _ => 1 - t)
  let height (z : ℝ) (θ : Weight 1) := envelope A (r z) 0 1 θ / Real.log 4
  let peak (z t h : ℝ) :=
    weight t ∈ simplex 1 ∧ height z (weight t) = h ∧
      IsGreatest (height z '' simplex 1) h ∧
      ∀ θ ∈ simplex 1, height z θ = h → θ = weight t
  (∀ i x, eucl x ≤ eucl ((A i).mulVec x)) ∧
  (A 0).transpose * A 0 = 1 ∧ (B 0).det = 1 ∧
  (B 0).trace = 8/5 ∧ ¬ IsIntegral ℤ (B 0).trace ∧
  (∀ n : ℕ, 0 < n → B 0 ^ n ≠ 1) ∧
  (∀ x, eucl x = 1 → ∃ n : ℕ, eucl ((B 1).mulVec ((B 0 ^ n).mulVec x)) < 1) ∧
  B 1 ^ 2 = -1 ∧
  (∃ C : ℝ, 0 < C ∧ ∀ i (n : ℕ) x, eucl ((B i ^ n).mulVec x) ≤ C * eucl x) ∧
  normal A = B ∧ unimod B ∧ F A = 1 ∧ L A = 1 ∧ F B < 1 ∧ endpoints B 0 1 ∧
  peak 0 (1/2) (1/2) ∧ peak (1/2) (1/3) (2/3) ∧ peak 1 0 1 ∧
  ∀ z : ℝ, 0 ≤ z →
    let D := extend A (r z)
    (∀ t ∈ Icc (0 : ℝ) 1, weight t ∈ simplex 1 ∧
      height z (weight t) = min (1 - t) (t + z * (1 - t))) ∧
    (z < 1 → peak z ((1 - z) / (2 - z)) (1 / (2 - z)) ∧
      F D < L D ∧ L D = (4 : ℝ) ^ (1 / (2 - z))) ∧
    (1 ≤ z → peak z 0 1 ∧ F D = 4 ∧ L D = 4) := by
  sorry

end Feedback
end
