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
# When does state feedback improve the rate of a linear switched system?

Haibo Lu, 24 December 2026. Statement catalogue under semantic review.
The declarations in `Claim` are propositions. No paper theorem has been proved here.
Original Lean source licensed under Apache-2.0.
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace Feedback
variable {m d k : ℕ}

-- @defs Core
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

-- @defs Norms
/-- All norms on the real vector space, with no smoothness or prescribed shape. -/
def IsNorm (N : Vec d → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
    (∀ c : ℝ, ∀ x, N (c • x) = |c| * N x) ∧ (∀ x y, N (x + y) ≤ N x + N y)

/-- Operator norm induced by N. -/
def op (N : Vec d → ℝ) (P : Mat d) : ℝ :=
  sSup {u | ∃ x, N x = 1 ∧ u = N (P.mulVec x)}

/-- Nonnegative nth root, used for positive lengths. -/
def root (n : ℕ) (x : ℝ) : ℝ := x ^ (1 / (n : ℝ))

/-- Vectors missed by all strict contractions at threshold r. -/
def missed (A : Family m d) (N : Vec d → ℝ) (r : ℝ) (x : Vec d) : Prop :=
  N x = 1 ∧ ∀ w : Word m, w ≠ [] → r ^ w.length ≤ N ((prod A w).mulVec x)

/-- A single finite length bound on all the words covering the sphere. -/
def covers (A : Family m d) (N : Vec d → ℝ) (r : ℝ) (n : ℕ) : Prop :=
  ∀ x, N x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ n ∧
    N ((prod A w).mulVec x) < r ^ w.length

-- @defs Finite
/-- Minimum product norm at length n. -/
def minOp (A : Family m d) (N : Vec d → ℝ) (n : ℕ) : ℝ :=
  sInf {a | ∃ w : Word m, w.length = n ∧ a = op N (prod A w)}

/-- The radius of the finite-horizon ball problem in (2.3). -/
def ballRadius (A : Family m d) (N : Vec d → ℝ) (n : ℕ) : ℝ :=
  sSup {a | ∃ x, N x = 1 ∧
    a = sInf {v | ∃ w : Word m, w.length = n ∧ v = N ((prod A w).mulVec x)}}

/-- Spectral radius over the complex numbers, also for a real matrix. -/
def rho (P : Mat d) : ℝ := (spectralRadius ℂ (P.map Complex.ofReal)).toReal

/-- A scaled trajectory tends to zero. -/
def decays (A : Family m d) (N : Vec d → ℝ) (r : ℝ)
    (σ : ℕ → Fin m) (x : Vec d) : Prop :=
  Tendsto (fun n => N ((prod A (first σ n)).mulVec x) / r ^ n) atTop (𝓝 0)

/-- State after n iterations of a stationary rule. -/
def closedLoop (A : Family m d) (π : Vec d → Fin m) (x : Vec d) (n : ℕ) : Vec d :=
  (fun y => (A (π y)).mulVec y)^[n] x

-- @group Rates Core Norms Finite
/-- §1 (1.1)–(1.2), §2. Both infima have nonempty domains in every norm.
The common-signal rate is unchanged if its constant may depend on the state. -/
def Claim.rates : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (commonRates A N).Nonempty ∧ (∀ x, (pointRates A N x).Nonempty) ∧
    IsGLB (commonRates A N) (L A) ∧
    IsGLB {r | 0 < r ∧ ∃ σ, ∀ x, ∃ C > 0, boundedAt A N r C σ x} (L A) ∧
    IsLUB {v | ∃ x : Vec d, x ≠ 0 ∧ v = sInf (pointRates A N x)} (F A) ∧
    0 ≤ F A ∧ F A ≤ L A

/-- §1–2. The norm and finite extrema in the formulas really exist.
The operator supremum also gives the maximum after taking any positive length root. -/
def Claim.extrema : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → IsNorm (eucl (d := d)) ∧
    ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
      (∀ P : Mat d, IsGreatest {v | ∃ x, N x = 1 ∧ v = N (P.mulVec x)} (op N P)) ∧
      (∀ w : Word m, w ≠ [] →
        IsGreatest {v | ∃ x, N x = 1 ∧ v = root w.length (N ((prod A w).mulVec x))}
          (root w.length (op N (prod A w)))) ∧
      ∀ n : ℕ,
        IsLeast {v | ∃ w : Word m, w.length = n ∧ v = op N (prod A w)} (minOp A N n) ∧
        (∀ x : Vec d, ∃ v, IsLeast
          {a | ∃ w : Word m, w.length = n ∧ a = N ((prod A w).mulVec x)} v) ∧
        IsGreatest {v | ∃ x, N x = 1 ∧ IsLeast
          {a | ∃ w : Word m, w.length = n ∧ a = N ((prod A w).mulVec x)} v} (ballRadius A N n)

/-- (1.1), (2.1)–(2.3). Limits, both orders of optimization and spectral radii. -/
def Claim.wordFormulas : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    Tendsto (fun n => root n (minOp A N n)) atTop (𝓝 (L A)) ∧
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (op N (prod A w))} (L A) ∧
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (rho (prod A w))} (L A) ∧
    IsGreatest {r | ∃ x, N x = 1 ∧ r = sInf {u | ∃ w : Word m, w ≠ [] ∧
      u = root w.length (N ((prod A w).mulVec x))}} (F A) ∧
    Tendsto (fun n => root n (ballRadius A N n)) atTop (𝓝 (F A)) ∧
    IsGLB {r | ∃ n > 0, r = root n (ballRadius A N n)} (F A)

/-- Lemma 2.1. A strict test, finite subcover and uniform control at all times. -/
def Claim.finiteCover : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    ∀ r : ℝ, 0 < r →
      (F A < r ↔ ∀ x, N x = 1 → ∃ w : Word m, w ≠ [] ∧
        N ((prod A w).mulVec x) < r ^ w.length) ∧
      (F A < r ↔ ∃ W : Finset (Word m), (∀ w ∈ W, w ≠ []) ∧
        ∀ x, N x = 1 → ∃ w ∈ W, N ((prod A w).mulVec x) < r ^ w.length) ∧
      (F A < r ↔ ∃ n ≥ 1, covers A N r n) ∧
      (F A < r → ∃ s ∈ Ioo 0 r, ∃ C > 0, ∀ x, ∃ σ, boundedAt A N s C σ x)

/-- Theorem A, geometric part. One direction works for every nonempty word. -/
def Claim.equalityWitness : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (F A = L A ↔ ∃ x, missed A N (L A) x) ∧
    (L A = 0 → F A = 0 ∧ ∀ x, N x = 1 → missed A N (L A) x)

/-- §2. Pointwise and common convergence for every positive scaling. -/
def Claim.scaledConvergence : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    ∀ r : ℝ, 0 < r → (F A < r ↔ ∀ x, ∃ σ, decays A N r σ x) ∧
      (L A < r ↔ ∃ σ, ∀ x, decays A N r σ x)

/-- §2. Common scaling for comparison, including systems with a zero rate. -/
def Claim.commonScale : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (∀ s : ℝ, 0 < s → F (s • A) = s * F A ∧ L (s • A) = s * L A) ∧
    (F A < L A ↔ ∃ r > 0, (∀ x, ∃ σ, decays A N r σ x) ∧
      ¬ ∃ σ, ∀ x, decays A N r σ x)

/-- §2. Upper semicontinuity in an indexed tuple and Borel stationary feedback. -/
def Claim.stationary : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → UpperSemicontinuous (F (m := m) (d := d)) ∧
    ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N → ∀ r > F A,
      ∃ π : Vec d → Fin m, Measurable π ∧
        (∀ (c : ℝ), c ≠ 0 → ∀ x, x ≠ 0 → π (c • x) = π x) ∧
        ∃ C > 0, ∀ x n, N (closedLoop A π x n) ≤ C * r ^ n * N x

/-- §1, §6–8. Simultaneous similarity, signs and relabelling.
Any indexing with the same image gives the same two rates. -/
def Claim.coordinates : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (∀ (B : Family m d) (P : Mat d), P.det ≠ 0 → (∀ i, P * A i = B i * P) →
      F A = F B ∧ L A = L B) ∧
    (∀ s : Fin m → ℝ, (∀ i, |s i| = 1) → F (fun i => s i • A i) = F A ∧
      L (fun i => s i • A i) = L A) ∧
    (∀ (k : ℕ) (B : Family k d), Set.range A = Set.range B → F A = F B ∧ L A = L B)

/-- §2.1. Invariance away from zero, rank one in the closure and zero products. -/
def Claim.invariant : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (0 < L A →
      (F A = L A ↔ ∃ S : Set (Vec d), S.Nonempty ∧ IsClosed S ∧
        (∃ c > 0, ∀ x ∈ S, c ≤ eucl x) ∧
        ∀ i x, x ∈ S → (L A)⁻¹ • (A i).mulVec x ∈ S) ∧
      (∀ P ∈ closure {M | ∃ w : Word m, M = (L A ^ w.length)⁻¹ • prod A w},
        Matrix.rank P = 1 → F A = L A)) ∧
    ((∃ w : Word m, w ≠ [] ∧ Matrix.rank (prod A w) = 1) → F A = L A) ∧
    ((∃ w : Word m, w ≠ [] ∧ prod A w = 0) → F A = 0 ∧ L A = 0)

/-- §2.1. A common invariant proper cone suffices, including the positive orthant. -/
def Claim.cone : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (∀ K : Set (Vec d), IsClosed K → Convex ℝ K → (interior K).Nonempty →
      (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) →
      (∀ x ∈ K, -x ∈ K → x = 0) → (∀ i x, x ∈ K → (A i).mulVec x ∈ K) →
      F A = L A) ∧ ((∀ i j l, 0 ≤ A i j l) → F A = L A)


-- @defs Shape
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

/-- Determinants may have either sign. -/
def unimod (A : Family m d) : Prop := ∀ i, |(A i).det| = 1

/-- Family obtained by selecting two modes in a specified order. -/
def duo (P Q : Mat d) : Family 2 d := ![P, Q]

-- @defs Geometry
/-- Number of different sets of nonzero scalar multiples at length n. -/
def classes (A : Family m d) (n : ℕ) : ℕ :=
  Set.ncard {S : Set (Mat d) | ∃ w : Word m, w.length = n ∧
    S = {P | ∃ c : ℝ, c ≠ 0 ∧ P = c • prod A w}}

/-- Maximum Euclidean operator norm at length n. -/
def maxOp (A : Family m d) (n : ℕ) : ℝ :=
  sSup {a | ∃ w : Word m, w.length = n ∧ a = op eucl (prod A w)}

/-- Second largest singular value, with multiplicity and indices starting at zero. -/
def second (P : Mat d) : ℝ := (Matrix.toEuclideanLin P).singularValues 1

/-- Advantages realized under a prescribed family restriction. -/
def values (m d : ℕ) (R : Family m d → Prop) : Set ℝ :=
  {u | ∃ A : Family m d, Function.Injective A ∧ R A ∧ 0 < L A ∧ u = L A / F A}

-- @group Range Core Norms Shape Geometry
/-- Proposition 4.1. Projective growth, joint spectral radius and strict estimate. -/
def Claim.volumeBound : Prop :=
  ∀ (m d : ℕ), 0 < m → 2 ≤ d → ∀ A : Family m d, 0 < L A →
    ∃ h M : ℝ, Tendsto (fun n => root n (classes A n)) atTop (𝓝 h) ∧
      Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) ∧
      1 ≤ h ∧ h ≤ m ∧ L A ≤ M ∧ L A / h ≤ F A ∧
      (F A < L A →
        let D := max 1 (Real.log (M / L A) / Real.log (L A / F A))
        L A / F A ≤ h ^ (D / (1 + D)) ∧ 1 < h)

/-- Proposition 4.1. Every asymptotically optimal sequence has the same second root. -/
def Claim.secondLimit : Prop :=
  ∀ (m d : ℕ), 0 < m → 2 ≤ d → ∀ A : Family m d, 0 < L A → F A < L A →
    ∀ w : ℕ → Word m, Tendsto (fun j => (w j).length) atTop atTop →
    Tendsto (fun j => root (w j).length (op eucl (prod A (w j)))) atTop (𝓝 (L A)) →
    Tendsto (fun j => root (w j).length (second (prod A (w j)))) atTop (𝓝 (L A))

/-- §4. A sequence with a fixed mode count can have varying dimensions. -/
def Claim.largeAdvantage : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ d : ℕ, 2 ≤ d → ∀ (A : Family m d) (M : ℝ), 0 < L A →
      Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) →
      let x := Real.log (L A / F A)
      Real.log m / 2 < x → x ^ 2 / (Real.log m - x) ≤ Real.log (M / L A)) ∧
    (∀ (d : ℕ → ℕ) (A : (j : ℕ) → Family m (d j)) (M : ℕ → ℝ),
      (∀ j, 0 < d j ∧ 0 < L (A j) ∧
        Tendsto (fun n => root n (maxOp (A j) n)) atTop (𝓝 (M j))) →
      Tendsto (fun j => L (A j) / F (A j)) atTop (𝓝 (m : ℝ)) →
      Tendsto (fun j => M j / L (A j)) atTop atTop)

/-- §4. Commuting modes, and the volume bound under invertibility. -/
def Claim.commutingAndDet : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    ((∀ i j, Commute (A i) (A j)) → F A = L A) ∧
    (regular A → (∑ i, |(A i).det|⁻¹) ^ (-(1 : ℝ) / d) ≤ F A)

/-- Corollary 4.2. Planar determinant modulus one. A singular planar mode gives equality. -/
def Claim.planarUnit : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2,
    (unimod B → 1 ≤ L B ∧ (F B < L B ↔ F B < 1) ∧
      (F B < L B → L B = 1 ∧ (Real.sqrt m)⁻¹ ≤ F B)) ∧
    (¬ regular B → F B = L B)

/-- Theorem B. The zero boundaries coincide and the upper endpoint is excluded. -/
def Claim.strictEndpoint : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (F A = 0 ↔ L A = 0) ∧
    (0 < L A → 0 < F A ∧ 1 ≤ L A / F A ∧ (2 ≤ m → L A / F A < m)) ∧
    (m = 1 ∨ d = 1 → F A = L A)

/-- Theorem B. Every value for exact mode and dimension counts, including degeneracy. -/
def Claim.range : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d →
    (m = 1 ∨ d = 1 → values m d (fun _ => True) = {1}) ∧
    (2 ≤ m → 2 ≤ d →
      values m d (fun _ => True) = Ico 1 (m : ℝ) ∧
      values m d (fun A => regular A ∧ upper A ∧ L A = 1) = Ico 1 (m : ℝ) ∧
      closure (values m d (fun A => rational A ∧ L A = 1)) = Icc 1 (m : ℝ) ∧
      closure (values m d (fun A => rational A ∧ regular A ∧ upper A ∧ L A = 1)) =
        Icc 1 (m : ℝ))

/-- Theorem B and §9. Real and rational planar suprema. No attainment is asserted. -/
def Claim.planarSup : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    IsLUB (values m 2 unimod) (Real.sqrt m) ∧
    IsLUB (values m 2 (fun A => rational A ∧ unimod A)) (Real.sqrt m) ∧
    IsLUB (values m 2 (fun A => rational A ∧ unimod A ∧ L A = 1)) (Real.sqrt m)

/-- Example 2.2. The full one-parameter family. -/
def Claim.signedPair : Prop :=
  ∀ s : ℝ, 1 < s → s ^ 3 ≤ 2 →
    let A := duo !![-s ^ 2, (s ^ 4)⁻¹; 0, (s ^ 4)⁻¹] !![-s⁻¹, 0; 0, s ^ 2]
    L A = 1 ∧ F A = s⁻¹

-- @defs Scaling
/-- Multiplying each letter by the exponential of its own cost. -/
def scale (A : Family m d) (c : Fin m → ℝ) : Family m d :=
  fun i => Real.exp (c i) • A i

/-- The simultaneous ray at time t. -/
def ray (B : Family m 2) (c : Fin m → ℝ) (t : ℝ) := scale B (fun i => t * c i)

/-- Open-loop log rate on this ray. -/
def ell (B : Family m 2) (c : Fin m → ℝ) (t : ℝ) := Real.log (L (ray B c t))

/-- Logarithmic feedback advantage. -/
def gap (B : Family m 2) (c : Fin m → ℝ) (t : ℝ) :=
  Real.log (L (ray B c t) / F (ray B c t))

/-- Half the log determinant modulus of each mode. -/
def costs (A : Family m 2) (i : Fin m) := Real.log |(A i).det| / 2

/-- Remove the determinant scale of each invertible planar mode. -/
def normal (A : Family m 2) := scale A (fun i => -costs A i)

-- @defs Costs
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

/-- Directional transition time, with h the finite H(c) on the contracting branch. -/
def tau (B : Family m 2) (c : Fin m → ℝ) (h : ℝ) (x : Vec 2) : EReal :=
  sSup {v : EReal | ∃ w : Word m, w ≠ [] ∧ directional B x w < 0 ∧
    v = if (w.length : ℝ) * h < cost c w then
      ↑(-directional B x w / (cost c w - (w.length : ℝ) * h)) else ⊤}

-- @group Ray Core Norms Shape Scaling Costs
/-- Theorem 5.1. The same normalized family is used in both cost functions. -/
def Claim.costCriterion : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ((∃ c, F (scale B c) < L (scale B c)) ↔ F B < 1) ∧
    ∀ c : Fin m → ℝ,
      IsGreatest (Kdir B c '' {x | eucl x = 1}) (K B c) ∧
      (F (scale B c) < L (scale B c) ↔ K B c < H B c) ∧
      (F (scale B c) < L (scale B c) →
        K B c = ↑(Real.log (F (scale B c))) ∧ H B c = ↑(Real.log (L (scale B c))))

/-- (5.3). Any finite cover of the given quality gives this penalty bound. -/
def Claim.penalty : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (k : ℕ) (δ : ℝ), 0 ≤ δ → δ < 1 →
    (∀ x, eucl x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ k ∧
      eucl ((prod B w).mulVec x) ≤ δ) →
    ∀ (c : Fin m → ℝ) (D : ℝ), (∀ i, 4 * k / (1 - δ) * |c i| ≤ D) →
      H B c = sInf {u : EReal | ∃ w : Word m, w ≠ [] ∧
        u = ↑((cost c w + D * distortion B w) / w.length)}

/-- Theorem C, interval and §5.2 transition formula. Positive infinity is allowed.
A finite endpoint always has equality. The two tests use one and the same word. -/
def Claim.transition : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B → ∀ c : Fin m → ℝ,
    (∀ t : ℝ, 0 < F (ray B c t) ∧ 0 < L (ray B c t) ∧
      (0 < gap B c t ↔ F (ray B c t) < L (ray B c t))) ∧
    (1 ≤ F B → ∀ t : ℝ, F (ray B c t) = L (ray B c t)) ∧
    (F B < 1 → ∃ (h : ℝ) (T : EReal), H B c = ↑h ∧ 0 < T ∧
      IsLeast (tau B c h '' {x | eucl x = 1}) T ∧
      (∀ t : ℝ, 0 ≤ t → H B (fun i => t * c i) = ↑(t*h)) ∧
      ∀ t : ℝ, 0 ≤ t →
        (0 < gap B c t ↔ (t : EReal) < T) ∧
        (T ≤ (t : EReal) → F (ray B c t) = L (ray B c t)) ∧
        (0 < gap B c t ↔ ∀ x, eucl x = 1 → ∃ w : Word m,
          w ≠ [] ∧ directional B x w < 0 ∧
          directional B x w + t * (cost c w - (w.length : ℝ) * h) < 0))

/-- Theorem C. The coefficient includes the cases s = 0 and s = t. -/
def Claim.rayBound : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (c : Fin m → ℝ) (s t : ℝ), 0 ≤ s → s ≤ t → 0 < t → 0 < gap B c t →
      ell B c s = s / t * ell B c t ∧
      (1 + s / t) / 2 * gap B c t ≤ gap B c s

/-- Theorem C, sharpness for every ratio and mode count. (9.7) even gives integer data
at the positive end. Rescaling c allows any specified t, with no rationality imposed at s. -/
def Claim.raySharp : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ (B : Family m 2) (c : Fin m → ℝ), unimod B ∧ Function.Injective B ∧
      Function.Injective (ray B c t) ∧ rational (ray B c t) ∧ integral (ray B c t) ∧
      0 < gap B c t ∧ gap B c (u * t) < ((1 + u) / 2 + ε) * gap B c t

/-- §5.2. Product comparison along the full line of costs. -/
def Claim.rayContinuity : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (c : Fin m → ℝ) (s t : ℝ),
      let C := sSup (Set.range fun i => |c i|)
      |ell B c s - ell B c t| ≤ C * |s - t| ∧
      |Real.log (F (ray B c s)) - Real.log (F (ray B c t))| ≤ C * |s - t|

-- @defs Blocks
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

-- @group Blocks Core Shape Scaling Blocks
/-- Theorem 6.1. Arbitrary main matrices, all finite numbers of positive scalar blocks,
attainment for each radius, including a main block of rate zero. -/
def Claim.blockDual : Prop :=
  ∀ (m d k : ℕ), 0 < m → 0 < d → 0 < k →
    ∀ (A : Family m d) (r : Fin m → Fin k → ℝ), (∀ i j, 0 < r i j) →
      ∀ feedback : Bool, IsGreatest (objective feedback A r '' simplex k)
        (logRate (radius feedback (extend A r)))

/-- §6.1, (6.1′). Signs are irrelevant, a column containing a zero may be dropped,
and adjoining a common positive scalar takes the maximum. -/
def Claim.scalarRules : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (feedback : Bool),
    (∀ (k : ℕ) (r : Fin m → Fin k → ℝ),
      radius feedback (extend A r) = radius feedback (extend A (fun i j => |r i j|))) ∧
    (∀ (r : Fin m → ℝ), (∃ i, r i = 0) →
      radius feedback (extend A (fun i (_ : Fin 1) => r i)) = radius feedback A) ∧
    ∀ s : ℝ, 0 < s →
      radius feedback (extend A (fun _ (_ : Fin 1) => s)) = max (radius feedback A) s

/-- §6.1. Equality for every positive reweighting passes to every such extension. -/
def Claim.scalarEquality : Prop :=
  ∀ (m d k : ℕ), 0 < m → 0 < d → 0 < k →
    ∀ (A : Family m d) (r : Fin m → Fin k → ℝ), (∀ i j, 0 < r i j) →
    (∀ c, F (scale A c) = L (scale A c)) → F (extend A r) = L (extend A r)

/-- §6.1. A singular planar mode forces equality with any number of scalar coordinates. -/
def Claim.singularBlocks : Prop :=
  ∀ (m k : ℕ), 0 < m → ∀ (A : Family m 2) (r : Fin m → Fin k → ℝ),
    ¬ regular A → F (extend A r) = L (extend A r)

-- @defs Frequencies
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

-- @defs Envelope
/-- T in (6.2b), the smaller of the two aggregate endpoint costs. -/
def envelope (A : Family 2 2) (r : Fin 2 → Fin k → ℝ) (lo hi : ℝ) (θ : Weight k) :=
  let line := fun i => θ.1 * costs A i + scalarCost r θ i
  min (avg line lo) (avg line hi)

/-- All weight assigned to the plane. -/
def vertex (k : ℕ) : Weight k := (1, 0)

/-- The face opposite the plane vertex. -/
def face (k : ℕ) := {θ ∈ simplex k | θ.1 = 0}

-- @group Split Core Norms Shape Scaling Costs Blocks Frequencies Envelope
/-- §6.2, (6.2a). A single pair of endpoints works for every choice of costs. -/
def Claim.endpointInterval : Prop :=
  ∀ B : Family 2 2, unimod B → F B < 1 →
    ∃ lo hi, endpoints B lo hi ∧ ∀ c, H B c = ↑(min (avg c lo) (avg c hi))

/-- Theorem 6.2. The face test is strict and the extra vertex test uses the original pair. -/
def Claim.splitTest : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (A : Family 2 2) (r : Fin 2 → Fin k → ℝ),
    regular A → (∀ i j, 0 < r i j) →
    let B := normal A
    let D := extend A r
    (1 ≤ F B → F D = L D) ∧
    (F B < 1 → ∃ lo hi V V₀ : ℝ, endpoints B lo hi ∧
      let T := envelope A r lo hi
      IsGreatest (T '' simplex k) V ∧ IsGreatest (T '' face k) V₀ ∧
      (F D < L D ↔ V₀ < V ∧ (T (vertex k) < V ∨ F A < L A)) ∧
      (F D < L D → Real.log (L D) = V))

/-- Example 6.3 and Figure 1. The actual envelope on the full simplex, its
maximizing plane weight, all three plotted peaks, and the two rate regimes. -/
def Claim.splitExample : Prop :=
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
    (1 ≤ z → peak z 0 1 ∧ F D = 4 ∧ L D = 4)

-- @defs Machines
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

/-- Totality in the same numbering. -/
def total (e : ℕ) : Prop := ∀ n, (run e n).Dom

-- @defs Inputs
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

-- @defs Slots
/-- A mode and its row and column. -/
abbrev Slot (m d : ℕ) := Fin m × Fin d × Fin d

/-- Change exactly the specified position. -/
def put (A : Family m d) (u : Slot m d) (t : ℝ) : Family m d :=
  fun i => Matrix.of fun j l => if (i, j, l) = u then t else A i j l

/-- All integer values of one entry of a fixed family, in exact input notation. -/
def intSlice (A : Family m d) (u : Slot m d) (z : Input) : Prop :=
  ∃ t : ℤ, presents (put A u t) z

-- @defs Hierarchy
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

-- @group Decision Core Shape Machines Inputs Slots Hierarchy
/-- §3. Exact input records cover every advertised family. Validity and integrality
of valid records are decidable. Division uses the represented positive denominator. -/
def Claim.representation : Prop :=
  (∀ a : ℤ, ∃ n, integer n = a) ∧ (∀ q : ℚ, ∃ n, rat n = q) ∧
    ComputablePred valid ∧ ComputablePred (fun z => valid z ∧ integral (read z)) ∧
    (∀ z, valid z → rational (read z) ∧ presents (read z) z) ∧
    (∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
      Function.Injective A → rational A → ∃ z, presents A z) ∧
    (∀ (m d : ℕ) (A : Family m d) (z : Input), presents A z →
      F (read z) = F A ∧ L (read z) = L A)

/-- §3. The sources of the unbounded-history and single-event reductions. -/
def Claim.programClasses : Prop :=
  complete REPred REPred (fun _ => True) halt ∧ ¬ ComputablePred halt ∧
    ¬ REPred (fun e => ¬ halt e) ∧ complete piTwo piTwo (fun _ => True) total

/-- Theorem A. General exact rational input and the rational F = 1 promise. -/
def Claim.rationalHierarchy : Prop :=
  classifications valid ∧ classifications (fun z => valid z ∧ F (read z) = 1) ∧
    piTwo (fun z => valid z ∧ equal z) ∧ sigmaTwo (fun z => valid z ∧ strict z)

/-- Theorem A. Fixed order five and fixed alphabet, or two modes of fixed order.
Section 11 also gives every larger fixed alphabet. -/
def Claim.integerHierarchy : Prop :=
  (∃ m : ℕ, 3 ≤ m ∧ oneSlotHierarchy m 5) ∧
  (∃ d : ℕ, 0 < d ∧ oneSlotHierarchy 2 d) ∧
  (∀ m : ℕ, 2 ≤ m → ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D,
    oneSlotHierarchy m d ∧ classifications (shape m d) ∧
    classifications (fun z => shape m d z ∧ F (read z) = 1))

-- @defs Tests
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

-- @group Certificates Core Norms Machines Inputs Tests
/-- §3, (3.1). The bounded search predicate is decidable. The threshold is strictly positive. -/
def Claim.certificates : Prop :=
  (∀ d : ℕ, 0 < d → IsNorm (supNorm (d := d))) ∧
  ComputablePred (fun x : Input × ℕ × ℕ =>
    valid x.1 ∧ 0 < rat x.2.1 ∧ covers (read x.1) supNorm (rat x.2.1) x.2.2) ∧
  (∀ z, valid z → (equal z ↔ ∀ r : ℚ, 0 < r → ∀ n ≥ 1, covers (read z) supNorm r n →
    ∃ w, w ≠ [] ∧ op supNorm (prod (read z) w) < (r : ℝ) ^ w.length)) ∧
  upperNames (fun z => F (read z)) ∧ upperNames (fun z => L (read z))

/-- §3. Two uniform strict upper tests and a semidecision given a name for L. -/
def Claim.rateSearches : Prop :=
  (∀ feedback : Bool, REPred (fun x : Input × ℕ =>
    valid x.1 ∧ radius feedback (read x.1) < (rat x.2 : ℝ))) ∧
  onDomain REPred (fun x : Input × ℕ => valid x.1 ∧ namesL x.1 x.2)
    (fun x => strict x.1)

/-- §3.3. A fixed positive rational separation makes equality semidecidable at F = 1. -/
def Claim.separatedEquality : Prop :=
  onDomain REPred (fun x : Input × ℕ => valid x.1 ∧ 0 < rat x.2 ∧ F (read x.1) = 1 ∧
    (L (read x.1) = 1 ∨ 1 + (rat x.2 : ℝ) ≤ L (read x.1))) (fun x => equal x.1)

-- @defs Algebraic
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

-- @group Algebraic Core Norms Shape Costs Machines Algebraic
/-- §5.1. Algebraic entries suffice to search for a strict contraction certificate.
Given programs for the costs, the same promise admits decreasing rational upper
approximations to H. No algebraic or real-valued decision oracle is postulated. -/
def Claim.effectivePenalty : Prop :=
  let D := fun z => algebraicData z ∧ unimod (algPairOfRows z) ∧ F (algPairOfRows z) < 1
  (∃ f : CostInput →. ℕ × ℕ, Partrec f ∧ ∀ z, D z → ∃ r ∈ f z,
    0 < rat r.1 ∧ rat r.1 < 1 ∧ ∀ x, eucl x = 1 → ∃ w : Word z.length,
      w ≠ [] ∧ w.length ≤ r.2 ∧ eucl ((prod (algPairOfRows z) w).mulVec x) ≤ rat r.1) ∧
  ∃ g : CostInput × ℕ →. ℕ, Partrec g ∧ ∀ z, D z → ∀ c, supplies z c →
    ∃ (a : ℕ → ℕ) (h : ℝ), H (algPairOfRows z) c = ↑h ∧
      (∀ n, a n ∈ g (z,n) ∧ h ≤ rat (a n)) ∧ Antitone (fun n => rat (a n)) ∧
      Tendsto (fun n => (rat (a n) : ℝ)) atTop (𝓝 h)

-- @defs Meter
/-- The 5 by 2 map (x,y) ↦ (xf,y) in (3.2). Transposing it with g gives the return projection. -/
def liftPlane (f : Vec 4) : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    if h : i.val < 4 then (if j = 0 then f ⟨i.val,h⟩ else 0) else (if j = 0 then 0 else 1)

/-- The three control matrices, including both signs of the off-diagonal entry. -/
def returns : Family 3 2 := ![!![1, 0; 0, 2], !![2, 1; 0, 1], !![2, -1; 0, 1]]

/-- All lifted letters and the three returns, acting on the same five coordinates. -/
def meter (G : Family m 4) (f g : Vec 4) : Family (m + 3) 5 :=
  Fin.append (extend G (fun _ (_ : Fin 1) => 1))
    (fun j => liftPlane f * returns j * (liftPlane g).transpose)

/-- Scalar tested between two visits to the plane. -/
def coeff (G : Family m 4) (f g : Vec 4) (w : Word m) :=
  dotProduct g ((prod G w).mulVec f)

-- @group Meter Core Norms Shape Scaling Blocks Meter
/-- Lemma 3.1. No restriction on the length of a run, including the empty run. -/
def Claim.returnBounds : Prop :=
  ∀ (m : ℕ) (G : Family m 4) (f g : Vec 4), integral G →
    (∀ j, ∃ a : ℤ, f j = a) → (∀ j, ∃ a : ℤ, g j = a) → dotProduct g f = 1 →
    let A := meter G f g
    F A = 1 ∧
    (∀ w, L A ≤ root (w.length + 1) (max 2 |coeff G f g w|)) ∧
    ∀ n : ℕ, 1 ≤ n → (∀ w, 2 ^ w.length ≤ |coeff G f g w| ^ n) → root (n + 1) 2 ≤ L A

-- @defs Tiles
/-- Concatenate all the strings on one side of a tile word. -/
def tape (x : Fin k → List ℕ) (w : Word k) := (w.map x).flatten

/-- Boundary equality X(w)#H = #ZY(w), with digits H = h and Z = h+1. -/
def history (a h : ℕ) (x y : Fin k → List ℕ) (w : Word k) : Prop :=
  tape x w ++ [a,h] = [a,h+1] ++ tape y w

/-- Value of a string read from the most significant digit to the least significant. -/
def digits (b : ℕ) (l : List ℕ) := l.foldl (fun n t => b*n+t) 0

/-- Prepend the leading digit one. -/
def numeral (b : ℕ) (l : List ℕ) : ℕ := b ^ l.length + digits b l

/-- (3.4a,b). On the initial tile the second string is replaced, not appended. -/
def tileMatrices (b a h : ℕ) (r : Fin k) (x y : Fin k → List ℕ) : Family k 3 :=
  fun i => !![(b : ℝ) ^ (x i).length, 0, ↑(digits b (x i));
               0, (if i = r then 0 else (b : ℝ) ^ (y i).length),
               (if i = r then ↑(numeral b ([a,h+1,a] ++ y i)) else ↑(digits b (y i)));
               0, 0, 1]

/-- The order-five family (3.5). The extra letter doubles the four-dimensional coefficient. -/
def fromTiles (M : Family k 3) (u v : Vec 3) : Family (k + 1 + 3) 5 :=
  meter (Fin.append (extend (fun i => (4 : ℝ) • M i) (fun _ (_ : Fin 1) => 1))
    (fun _ : Fin 1 => (2 : ℝ) • (1 : Mat 4))) (Fin.append u ![1]) (Fin.append v ![2])

-- @group Histories Core Norms Scaling Blocks Machines Inputs Meter Tiles
/-- §3.2 (3.3)–(3.5). The compiler is part of the claim. Every successful initial
segment of the computation has one history, of at least that length. The reset can be
used only once in a matching word. The finite and infinite cases determine L exactly. -/
def Claim.historyCompiler : Prop :=
  ∃ (k b a h : ℕ) (r j : Fin k) (x y : Fin k → List ℕ)
    (init : ℕ → List ℕ) (code : ℕ → Input),
    2 ≤ b ∧ a < b ∧ h+1 < b ∧ a ≠ h ∧ a ≠ h+1 ∧ r ≠ j ∧
    x r = [h+1] ∧ x j = [a] ∧ y j = [a] ∧ Computable init ∧ Computable code ∧
    ∀ e : ℕ,
      let Y := fun i => if i = r then init e else y i
      let S := {w | history a h x Y w}
      let M := tileMatrices b a h r x Y
      let u : Vec 3 := ![1, ↑(numeral b [a,h+1]), 1]
      let v : Vec 3 := ![(b : ℝ)^2, -1, ↑(digits b [a,h])]
      let A := fromTiles M u v
      (∀ i, x i ≠ [] ∧ Y i ≠ [] ∧ ∀ d ∈ x i ++ Y i, d < b) ∧
      (∃ f : Word k → ℕ, BijOn f S {n | ∀ l < n, (run e l).Dom} ∧
        ∀ w ∈ S, f w ≤ w.length) ∧
      (∀ w ∈ S, ∃ tail, w = j :: r :: tail ∧ r ∉ tail) ∧
      dotProduct v u = -1 ∧ (∀ w, dotProduct v ((prod M w).mulVec u) = 0 ↔ w ∈ S) ∧
      presents A (code e) ∧ F A = 1 ∧
      (total e ↔ ∀ N, ∃ w ∈ S, N ≤ w.length) ∧
      (total e ↔ L A = 1) ∧
      (¬ total e → ∃ n, IsGreatest (insert 1 (List.length '' S)) n ∧ L A = root (n+1) 2)

-- @defs Binary
/-- Two bit matrices for k+2 letters, with k+1 unfinished prefixes.
Source and destination copies are numbered by the lengths of their prefixes. -/
def prefixPair (A : Family (k+2) d) : Family 2 ((k+1)*d) :=
  fun i => Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun (p q : Fin (k+1) × Fin d) =>
      if i = 0 then
        if p.1 = 0 then A q.1.castSucc p.2 q.2 else 0
      else if q.1 = Fin.last k then
        if p.1 = 0 then A (Fin.last (k+1)) p.2 q.2 else 0
      else if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0)

/-- Slot of a leaf ending in zero. The first coordinate of the new row is the root. -/
def leafSlot (q : Fin (k+1)) (j l : Fin d) : Slot 2 ((k+1)*d) :=
  (0, finProdFinEquiv (0, j), finProdFinEquiv (q, l))

-- @group Bits Core Norms Shape Machines Inputs Slots Binary
/-- §3.3 (3.6). Shared leaf positions, control of both radii at bit times,
and one total compiler for every valid tuple of size at least three. -/
def Claim.bitCode : Prop :=
  (∀ (k d : ℕ), 0 < k → 0 < d → ∀ A : Family (k+2) d,
    Function.Injective (prefixPair A) ∧
    (integral A → integral (prefixPair A)) ∧
    (∀ (q : Fin (k+1)) (j l : Fin d) (t : ℝ),
      prefixPair (put A (q.castSucc,j,l) t) = put (prefixPair A) (leafSlot q j l) t) ∧
    (F A = 1 → F (prefixPair A) = 1 ∧ root (k+1) (L A) ≤ L (prefixPair A) ∧
      (L A = 1 ↔ L (prefixPair A) = 1))) ∧
  ∃ f : Input → Input, Computable f ∧
    ∀ (k d : ℕ), 0 < k → ∀ (A : Family (k+2) d) z, presents A z →
      presents (prefixPair A) (f z)

-- @defs Separation
/-- F = 1 with a prescribed minimum separation on the L side. -/
def separation (ε : ℚ) (z : Input) :=
  F (read z) = 1 ∧ (L (read z) = 1 ∨ 1 + (ε : ℝ) ≤ L (read z))

/-- A fixed integer slot with two branches, selected by actual halting. -/
def separatedSlot (m d : ℕ) (b : ℝ) : Prop :=
  ∃ (A : Family m d) (u : Slot m d) (f : ℕ → Input) (v : ℕ → ℕ),
    integral A ∧ Computable f ∧ Computable v ∧
    (∀ e, presents (put A u (integer (v e))) (f e) ∧ F (read (f e)) = 1 ∧
      (halt e → L (read (f e)) = 1) ∧ (¬ halt e → b ≤ L (read (f e)))) ∧
    ∀ ε : ℚ, 0 < ε → 1 + (ε : ℝ) ≤ b →
      complete REPred REPred (fun z => intSlice A u z ∧ separation ε z) equal

-- @group Separation Core Norms Shape Machines Inputs Slots Separation
/-- §3.3. Before binary encoding the open rates are exactly 1 and √2.
In the binary construction the lower bound suffices, including the boundary separation. -/
def Claim.separatedSlots : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ separatedSlot k 5 (Real.sqrt 2) ∧
    separatedSlot 2 (5 * (k-1)) (root (2 * (k-1)) 2) ∧
    ∃ (A : Family k 5) (u : Slot k 5) (f : ℕ → Input), integral A ∧ Computable f ∧
      ∀ e, intSlice A u (f e) ∧ F (read (f e)) = 1 ∧
        (halt e → L (read (f e)) = 1) ∧ (¬ halt e → L (read (f e)) = Real.sqrt 2)

-- @defs Accuracy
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

-- @group Accuracy Core Shape Machines Inputs Slots Accuracy
/-- (10.1). A computable halting reduction with two integer letters and a single
varying entry of letter zero, including the survival assertion for every prefix. -/
def Claim.idleCode : Prop :=
  ∃ (k : ℕ) (Q : Family 2 (3 * (k - 1))) (u : Slot 2 (3 * (k - 1))) (v : ℕ → ℕ),
    3 ≤ k ∧ integral Q ∧ u.1 = 0 ∧ Computable v ∧
    ∃ x : Vec (3 * (k - 1)), (∀ j, ∃ n : ℤ, x j = n) ∧
    ∀ e, let B := put Q u (integer (v e))
         B 0 ^ 2 = B 0 ∧ B 1 ^ (k-1) = 1 ∧
         (halt e ↔ ∃ w : Word 2, w ≠ [] ∧ prod B w = 0) ∧
         (¬ halt e → ∀ w, (prod B w).mulVec x ≠ 0)

/-- Theorem 10.1 and Table 1. The dimension threshold precedes both m and c. -/
def Claim.fixedL : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ (d m : ℕ), D ≤ d → 2 ≤ m →
    complete REPred REPred (fun z => shape m d z ∧ L (read z) = 1) strict ∧
    ∀ c : ℚ, admissible m c → fixedHardness m d c

/-- Theorem B, optimal absolute error. The least error is attained by the midpoint
itself. No requirement that an estimator be correct or halt outside its promise. -/
def Claim.optimalError : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ (d m : ℕ), D ≤ d → 2 ≤ m →
    let E := ((m : ℝ) - 1) / 2
    IsLeast {e | ∃ g, achieves m d g e} E ∧
      ∃ q : ℕ, rat q = ((m : ℚ) + 1) / 2 ∧ achieves m d (fun _ => Part.some q) E

/-- §10.1. The variable integer occurs in rational matrices. Fully integral families
with L = 1 have no strict improvement. -/
def Claim.integralBoundary : Prop :=
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d, integral A →
    (F A < 1 ↔ ∃ w : Word m, w ≠ [] ∧ prod A w = 0) ∧ (L A = 1 → F A = 1)

-- @defs Changes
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

-- @defs Levels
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

-- @group Changes Core Shape Machines Inputs Changes Levels
/-- Theorem 10.2. The dimension constant depends only on m and γ. The dimension and
fixed modes are chosen before the source problem and before its input. -/
def Claim.changeBound : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ γ : ℚ, 1 < γ → γ < m →
    ∃ C : ℕ, 0 < C ∧ ∀ a b : ℚ, 0 < a → a ≤ b → ∀ k : ℕ, levelCount a b γ k → 1 ≤ k →
      changeComplete (2*k) (separated m a b γ) strict ∧
      ∃ (d : ℕ) (A : Family m d) (i : Fin m), 0 < d ∧ d ≤ C*k ∧ rational A ∧
        changeComplete (2*k) (gridSlice A i a b γ k) strict ∧
        ∀ g : ℕ × ℕ → Bool, Computable g → (∀ x, g (x,0) = false) →
          (∀ x s, changes (fun n => g (x,n)) s ≤ 2*k) →
          ∃ f : ℕ → Input, Computable f ∧ ∀ x, gridSlice A i a b γ k (f x) ∧
            ∃ s, ∀ t ≥ s, respond a γ k (changes (fun n => g (x,n)) t) (f x)

/-- §10.2. The threshold count is uniformly computable from fractions, including
the case where b/a is an exact power. No real logarithm oracle is supplied. -/
def Claim.countLevels : Prop :=
  ∃ f : ℕ × ℕ × ℕ → ℕ, Computable f ∧ ∀ i j h,
    let a := rat i
    let b := rat j
    let γ := rat h
    0 < a → a ≤ b → 1 < γ → ∀ n, levelCount a b γ n ↔ n = f (i,j,h)

/-- §10.2. No gain at k = 0 or γ ≥ m. Each higher threshold uses one strict
and one weak comparison. -/
def Claim.thresholds : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ a b γ : ℚ, 0 < a → a ≤ b → 1 < γ →
    ∀ k : ℕ, levelCount a b γ k → ∀ z, separated m a b γ z →
      ((k = 0 ∨ (m : ℚ) ≤ γ) → equal z) ∧
      (strict z ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
        F (read z) < ↑(a * γ ^ j) ∧ ↑(a * γ ^ j) ≤ L (read z))

/-- §10.2. Strictness of the hierarchy and the difference characterization at level two. -/
def Claim.changeHierarchy : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ S, nCE n S ∧ ¬ nCE (n-1) S) ∧
  ∀ S : ℕ → Prop, nCE 2 S ↔ ∃ U V, REPred U ∧ REPred V ∧ (∀ x, S x ↔ U x ∧ ¬ V x)

-- @defs TwoValues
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

-- @group TwoValues Core Shape Machines Inputs Slots Accuracy Changes TwoValues
/-- Corollary 10.3 and Table 1. The specified rate matters even at two possible levels. -/
def Claim.twoRatePromises : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ c : ℚ, admissible m c →
    twoClasses (twoValues m c) c ∧
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, twoClasses (fun z => twoValues m c z ∧ z.2.1 = d) c

-- @defs PlanarData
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

-- @defs BlockData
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

-- @defs EndpointData
/-- Rational invertible pairs for which the normalized feedback rate is below one. -/
def contracted (z : Input) := invPair z ∧ F (normal (plane z)) < 1

/-- Uniform precision algorithm on the promise for the left endpoint. -/
def computesLeft := approximable contracted (fun z => sInf (balanced (normal (plane z))))

-- @group Cuts Core Norms Shape Scaling Costs Blocks Frequencies Machines Inputs PlanarData BlockData EndpointData
/-- Proposition 6.4. Computability of the left endpoint on the contracting promise
is equivalent to either semidecision without that promise. The last implication covers
all rational planar pairs, including singular ones. -/
def Claim.cuts : Prop :=
  (computesLeft ↔ onDomain REPred blockData blockStrict) ∧
  (computesLeft ↔ onDomain REPred commonData blockStrict) ∧
  ((computesLeft ∨ onDomain REPred blockData blockStrict ∨ onDomain REPred commonData blockStrict) →
    onDomain REPred (pairData 2) planeStrict)

/-- §11. For equal costs there is no endpoint test. Scaling restores the original
pair in either order of costs. Singular pairs have equality. -/
def Claim.equalCosts : Prop :=
  ∀ A : Family 2 2, (¬ regular A → F A = L A) ∧ (regular A →
    unimod (normal A) ∧ scale (normal A) (costs A) = A ∧
    (F A < L A → F (normal A) < 1) ∧
    (costs A 0 = costs A 1 → (F A < L A ↔ F (normal A) < 1)))

/-- §11. Unequal ordered costs. Only the normalized feedback promise is made.
Both tests yield upper cuts, without assuming a two-sided algorithm for the endpoint. -/
def Claim.remainingTest : Prop :=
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
      (if useH then H (normal A) c else K (normal A) c) < ↑(Real.log (rat x.2)))

-- @defs Rotation
/-- A proper planar isometry of infinite order for the positive metric G. -/
def infiniteRotation (G P : Mat 2) :=
  G.PosDef ∧ P.det = 1 ∧ P.transpose * G * P = G ∧ ∀ n : ℕ, 0 < n → P ^ n ≠ 1

/-- Norm in the G metric. -/
def metricNorm (G : Mat 2) (x : Vec 2) := Real.sqrt (dotProduct x (G.mulVec x))

/-- Trace test from the end of §5.2. -/
def traceTest (P : Mat 2) :=
  let t := (Matrix.trace P) ^ 2 / P.det
  0 < P.det ∧ t < 4 ∧ ¬ ∃ n : ℤ, t = n

/-- The explicit elliptic metric, with the sign chosen to make it positive definite. -/
def ellipticMetric (P : Mat 2) : Mat 2 :=
  (if P 1 0 < 0 then (-1 : ℝ) else 1) •
    !![2*P 1 0, P 1 1 - P 0 0; P 1 1 - P 0 0, -2*P 0 1]

-- @group Rotations Core Norms Shape Scaling Machines Inputs PlanarData Rotation
/-- §5.2. Irrational rotation as the cheaper normalized letter, in any such metric. -/
def Claim.rotationThreshold : Prop :=
  ∀ (B : Family 2 2) (G : Mat 2), unimod B → infiniteRotation G (B 0) →
    ∀ u : ℝ, 0 ≤ u →
      let A := duo (B 0) (Real.exp u • B 1)
      L A = 1 ∧ (F A < L A ↔ u < Real.log (op (metricNorm G) (B 1)))

/-- §5.2. Rational recognition, explicit metric, computation of the threshold and exact decision. -/
def Claim.rotationAlgorithm : Prop :=
  (∀ A : Family 2 2, rational A → regular A → 0 < (A 0).det →
    (traceTest (A 0) ↔ ∃ G, infiniteRotation G (normal A 0)) ∧
    (traceTest (A 0) → infiniteRotation (ellipticMetric (A 0)) (normal A 0))) ∧
  let D := fun z => invPair z ∧ traceTest (plane z 0) ∧ costs (plane z) 0 ≤ costs (plane z) 1
  decides D planeStrict ∧ approximable D
    (fun z => Real.log (op (metricNorm (ellipticMetric (plane z 0))) (normal (plane z) 1)))

-- @defs Diagonal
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

-- @defs Signs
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

-- @group Coupling Core Shape Diagonal Signs
/-- (7.1) and §8. Frequency optimization for all family sizes and the diagonal lower bound. -/
def Claim.triangularRates : Prop :=
  (∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d, regular A → upper A →
    IsLeast ((fun p => sSup (Set.range (diagCost A p))) '' frequencies m) (Real.log (L A))) ∧
  (∀ d : ℕ, 0 < d → ∀ A : Family 2 d, regular A → upper A →
    IsLeast (roof A '' Icc (0 : ℝ) 1) (Real.log (L A)) ∧
    (∀ j, min (line A j 0) (line A j 1) ≤ Real.log (F A)) ∧
    (optimum A 0 ∨ optimum A 1 ∨ (∃ p q, optimum A p ∧ optimum A q ∧ p ≠ q) ∨
      (∃ p j, optimum A p ∧ line A j p = roof A p ∧ line A j 0 = line A j 1) → F A = L A))

/-- Theorem 7.1. Existence is included. The criterion works for every allowed choice
of dominant words and vectors. A negative ratio reduces the test to nonvanishing. -/
def Claim.coupling : Prop :=
  ∀ (d : ℕ) (A : Family 2 d) (a b : Fin d), critical A a b →
    (∃ X Y l v, signData A a b X Y l v) ∧
    ∀ X Y l v, signData A a b X Y l v →
      (F A < L A ↔ bothSigns (signs A a b l v)) ∧
      ((∃ i, A i a a / A i b b < 0) →
        (F A < L A ↔ ∃ t ∈ signs A a b l v, t ≠ 0))

/-- Example 7.2. The specified dominant letters, row and column give the two
pairings on the empty word and [0,1]. The two subblocks minimize at opposite ends. -/
def Claim.positiveExample : Prop :=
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
  ∀ j : Fin 3, j.val < 2 → F (block j) = L (block j)

-- @defs Line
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

/-- An invariant real line, without choosing a triangularizing basis. -/
def commonLine (A : Family 2 2) :=
  ∃ x : Vec 2, x ≠ 0 ∧ ∀ i, ∃ c : ℝ, (A i).mulVec x = c • x

/-- Slope after an affine change of the direction coordinate, t ↦ s t + u.
The resulting action is obtained by conjugation. -/
def newSlope (P : Mat 2) := P 0 0 / P 1 1

/-- Translation of t ↦ s f((t-u)/s) + u, where f is induced by P. -/
def newOffset (P : Mat 2) (s u : ℝ) := s * P 0 1 / P 1 1 + (1-newSlope P) * u

-- @group Line Core Shape Scaling Blocks Line
/-- Theorem 7.3 in a basis starting on the common line. In the second test the
same permutation is applied to the planar block and all its scalars. -/
def Claim.lineTest : Prop :=
  ∀ A : Family 2 2, regular A → upper A →
    (F A < L A ↔ ∃ σ : Equiv.Perm (Fin 2), crossTest (A ∘ σ)) ∧
    ∀ (k : ℕ) (r : Fin 2 → Fin k → ℝ), 0 < k → (∀ i j, 0 < r i j) →
      (F (extend A r) < L (extend A r) ↔
        ∃ σ : Equiv.Perm (Fin 2), crossTest (A ∘ σ) ∧ scalarTest (A ∘ σ) (r ∘ σ))

/-- Proposition 7.6. A given optimal ordered pair determines the normalization.
If both determinants are positive the answer is a single invariant half-line test. -/
def Claim.halfLine : Prop :=
  ∀ (m : ℕ) (A : Family m 2), regular A → upper A →
    ∀ i j, crossing (duo (A i) (A j)) → ¬ Commute (A i) (A j) →
    L (duo (A i) (A j)) = L A →
      (((A i).det < 0 ∨ (A j).det < 0) → F A < L A) ∧
      (0 < (A i).det → 0 < (A j).det →
        ∃ s u : ℝ, s ≠ 0 ∧ newOffset (A i) s u = 0 ∧ newOffset (A j) s u = 1 ∧
          1 < newSlope (A i) ∧ newSlope (A j) ∈ Ioo (0 : ℝ) 1 ∧
          (F A = L A ↔ ∃ r : ℝ, ∀ h, 0 < newSlope (A h) ∧
            0 ≤ (newSlope (A h) - 1) * r + newOffset (A h) s u))

-- @defs Queries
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

-- @group Arithmetic Core Shape Scaling Blocks Machines Inputs PlanarData BlockData Line Queries
/-- Proposition 7.4. A computable list of at most k queries, or immediate rejection.
A single scalar and determinant modulus one suffice in the reverse direction. -/
def Claim.logReductions : Prop :=
  (∃ f : BlockInput → Option (List Query), Computable f ∧ ∀ x, lineData x →
    match f x with
    | none => ¬ blockStrict x
    | some qs => qs.length ≤ x.2.length ∧ (∀ q ∈ qs, queryData q) ∧
        (blockStrict x ↔ ∀ q ∈ qs, lessLog q)) ∧
  ∃ g : Query → BlockInput, Computable g ∧ ∀ q, queryData q →
    lineData (g q) ∧ (g q).2.length = 1 ∧ unimod (plane (g q).1) ∧
      (lessLog q ↔ blockStrict (g q))

/-- Corollary 7.5. The arithmetic rigidity needed for exact tie detection.
Four exponentials is a proof dependency, with no extra assumption here. -/
def Claim.logRigidity : Prop :=
  ∀ x y u v : ℚ, 1 < x → 1 < y → 1 < u → 1 < v →
    Real.log u / Real.log x = Real.log v / Real.log y →
    Irrational (Real.log u / Real.log x) → ∃ q : ℚ, Real.log x / Real.log y = q

/-- Corollary 7.5. Exact decisions for the planar and augmented invariant-line classes. -/
def Claim.lineAlgorithm : Prop :=
  decides queryData lessLog ∧
  decides queryData (fun q => Real.log (rat q.2.2.1) / Real.log (rat q.1) =
    Real.log (rat q.2.2.2) / Real.log (rat q.2.1)) ∧
  decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict ∧
  decides lineData blockStrict ∧
  decides lineData (fun x => F (extend (plane x.1) (extras x)) = L (extend (plane x.1) (extras x)))

-- @defs CriticalData
/-- Read a square pair in the size carried by the record. -/
def suppliedPair (z : Input) := pairAt z.2.1 z

/-- The promise identifies neither critical index to the algorithm. -/
def criticalData (z : Input) :=
  pairData z.2.1 z ∧ ∃ a b, critical (suppliedPair z) a b

/-- Positive diagonals in dimension three. The two letters need not be different. -/
def orderThree (z : Input) := pairData 3 z ∧ positiveTri (pairAt 3 z)

/-- The strict, exactly two critical indices promise of Theorem 7.7. -/
def threeSeparated (z : Input) := orderThree z ∧ criticalData z

-- @group Structured Core Shape Machines Inputs PlanarData Diagonal CriticalData
/-- §8 opening. Uniform computation of L and semidecision of strict gain for arbitrary
rational invertible triangular families. -/
def Claim.triangularAlgorithm : Prop :=
  let D := fun z => valid z ∧ regular (read z) ∧ upper (read z)
  approximable D (fun z => L (read z)) ∧ onDomain REPred D strict

/-- Theorem 7.1 and the paragraph following Theorem 7.7. Signs are checked separately
within each mode. There can be arbitrary further coordinates outside the critical block. -/
def Claim.signAlgorithm : Prop :=
  onDomain REPred criticalData strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧
      ∃ i, suppliedPair z i a a / suppliedPair z i b b < 0) strict ∧
  decides (fun z => criticalData z ∧
    ∃ a b, critical (suppliedPair z) a b ∧ b.val = a.val + 2 ∧
      ∀ i j, a ≤ j → j ≤ b → 0 < suppliedPair z i a a * suppliedPair z i j j) strict

/-- Theorem D and Theorem 7.7. Both sides are decidable on all positive triangular
rational triples. The separated subproblem also has its own decision obligation. -/
def Claim.orderThreeDecision : Prop :=
  decides orderThree equal ∧ decides orderThree strict ∧
    decides threeSeparated equal ∧ decides threeSeparated strict

-- @defs Series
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

-- @defs Chart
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

-- @group Endpoints Core Shape Diagonal Signs Line Series Chart
/-- Theorem 7.7, Steps 1–4. Only the outer crossing can give strict improvement.
The chart exists after the specified reversal and every such chart gives the sign test. -/
def Claim.threeChart : Prop :=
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
          (F A < L A ↔ chartGain a' b' r' s' c d' u v)))

/-- (7.12), Step 5 and Lemma C.1. The interpolated series converges for real data.
For rational data an irrational frequency makes the finite endpoint irrational. -/
def Claim.seriesArithmetic : Prop :=
  (∀ a b r s : ℝ, seriesData a b r s → Summable (summand a b r s)) ∧
  (∀ a b r s : ℚ, seriesData a b r s →
    (Irrational (nu a b) → Irrational (star a b r s)) ∧
    (¬ Irrational (nu a b) → ∃ q : ℚ, star a b r s = q) ∧
    (otherEnd a r s = ⊤ ∨ ∃ q : ℚ, otherEnd a r s = ↑(q : ℝ)))

/-- Example 7.8. A fixed translation in the first family and the unshifted
second chart, the values in (7.12), and both strict intervals for real z. -/
def Claim.chartExamples : Prop :=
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
    (F A < L A ↔ z ∈ Ioo x (4/11))

-- @defs SeriesInput
/-- Exact fractions a,b,r,s in this order. -/
abbrev SeriesInput := ℕ × ℕ × ℕ × ℕ

/-- Input promise for the finite mechanical endpoint. -/
def seriesPromise (x : SeriesInput) :=
  seriesData (rat x.1) (rat x.2.1) (rat x.2.2.1) (rat x.2.2.2)

/-- The finite endpoint as a function on exact input records. -/
def finiteEnd (x : SeriesInput) :=
  star (rat x.1) (rat x.2.1) (rat x.2.2.1) (rat x.2.2.2)

-- @group SeriesDecision Machines Series SeriesInput
/-- Theorem 7.7, Step 5. The series is computable on its promise, including
when r = 1. Comparison to an arbitrary rational distinguishes all three answers. -/
def Claim.endpointAlgorithm : Prop :=
  approximable seriesPromise finiteEnd ∧
  decides seriesPromise (fun x => Irrational (nu (rat x.1) (rat x.2.1))) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 < rat x.2) ∧
  decides (fun x : SeriesInput × ℕ => seriesPromise x.1) (fun x => finiteEnd x.1 = rat x.2)

-- @defs TwoSlots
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

-- @group TriHard Core Shape Machines Inputs Slots Diagonal TwoSlots
/-- Theorem D, Theorem 8.1. One column of one mode in order six. Clearing a single
common denominator gives the integer version with exactly the same positive diagonals
up to this fixed factor. -/
def Claim.sixDimensional : Prop :=
  ∃ (m D : ℕ) (A : Family m 6) (u v : Slot m 6),
    2 ≤ m ∧ 1 < D ∧ rational A ∧ positiveTri A ∧ L A = 1 ∧
    allowedSlots u v ∧ u.2.2 = v.2.2 ∧
    (∀ x y : ℚ, Function.Injective (fill A u v x y) ∧
      positiveTri (fill A u v x y) ∧ L (fill A u v x y) = 1) ∧
    slotComplete A u v false ∧
    let B := fun i => (D : ℝ) • A i
    integral B ∧ positiveTri B ∧ L B = D ∧ slotComplete B u v true ∧
      (∀ x y : ℤ, integral (fill B u v x y) ∧ positiveTri (fill B u v x y) ∧
        L (fill B u v x y) = D)

/-- Theorem D, Theorem 8.2. Two integer entries in one row of one rational mode.
The dimension and the two critical indices are fixed, as are both diagonals. -/
def Claim.twoModes : Prop :=
  ∃ (d : ℕ) (A : Family 2 d) (u v : Slot 2 d) (a b : Fin d),
    rational A ∧ positiveTri A ∧ L A = 1 ∧ allowedSlots u v ∧ u.2.1 = v.2.1 ∧
    (∀ x y : ℚ, let B := fill A u v x y
                Function.Injective B ∧ positiveTri B ∧ L B = 1 ∧ critical B a b ∧ optimum B (1/2)) ∧
    slotComplete A u v true ∧ slotComplete A u v false

-- @defs OneSlot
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

-- @group OneEntry Core Shape Machines Inputs Slots Diagonal OneSlot
/-- Theorem 8.2, last assertion, and Corollary 8.3, last assertion. At most two
closed intervals, possibly empty or unbounded. Each fixed pair has its own integer
algorithm. No universal reduction to the rational-parameter problem is possible. -/
def Claim.oneParameter : Prop :=
  ∀ (d : ℕ) (A : Family 2 d) (a b : Fin d), critical A a b →
    ∀ u : Slot 2 d, u.2.1 < u.2.2 →
      (∃ I J : Set ℝ, IsClosed I ∧ IsClosed J ∧ I.OrdConnected ∧ J.OrdConnected ∧
        {t | F (put A u t) = L (put A u t)} = I ∪ J) ∧
      ComputablePred (integerGain A u) ∧
      ¬ hard REPred (fun _ => True) (rationalGain A u)

/-- Corollary 8.3. Every such cut is realized with nonconstant affine dependence on t.
The same entry and change of basis work for the whole interval of rational parameters. -/
def Claim.leftCuts : Prop :=
  ∀ α ∈ Ioo (0 : ℝ) 1, fromBelow α →
    ∃ (d : ℕ) (A : Family 2 (d+2)) (u : Slot 2 (d+2)) (a b : ℚ),
      rational A ∧ positiveTri A ∧ L A = 1 ∧ u.2.1 < u.2.2 ∧ a ≠ 0 ∧
      let B := fun t : ℝ => put A u ((a : ℝ)*t + b)
      bitTemplate B ∧
      ∀ t ∈ Icc (0 : ℚ) 1, L (B t) = 1 ∧ (F (B t) < L (B t) ↔ (t : ℝ) < α)

/-- Theorem D and Corollary 8.3. A single varying rational entry can be undecidable
even in a fixed positive-diagonal pair of the two-critical type. -/
def Claim.undecidableEntry : Prop :=
  ∃ (d : ℕ) (A : Family 2 (d+2)) (a b : Fin (d+2)) (u : Slot 2 (d+2))
      (c l : ℚ) (α : ℝ),
    rational A ∧ u.2.1 < u.2.2 ∧ c ≠ 0 ∧ α ∈ Ioo (0 : ℝ) 1 ∧ fromBelow α ∧
    bitTemplate (fun t : ℝ => put A u ((c : ℝ)*t + l)) ∧
    (∀ t ∈ Icc (0 : ℚ) 1, F (put A u ↑(c*t+l)) < 1 ↔ (t : ℝ) < α) ∧
    ¬ decides (fun n => rat n ∈ Icc (0 : ℚ) 1) (fun n => (rat n : ℝ) < α) ∧
    (∀ q : ℚ, let B := put A u q
              positiveTri B ∧ L B = 1 ∧ critical B a b ∧ Function.Injective B) ∧
    REPred (rationalGain A u) ∧ ¬ ComputablePred (rationalGain A u) ∧
    ¬ decides (fun z => ∃ q : ℚ, presents (put A u q) z) equal

-- @defs Subsequence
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

-- @group Subsequence Core Shape Machines Diagonal Signs OneSlot Subsequence
/-- §8.2, Steps 1–2. Existence of the polynomial for the chosen numbering is
a conclusion. So are the exact sign test, rational linear representation and
transfer through the two matrices (8.2), including the padding limit (8.4). -/
def Claim.subsequenceReduction : Prop :=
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
      L A = 1 ∧ (halt e ↔ F A < L A)

-- @defs Affine
/-- K ranges through the large integers coprime to a fixed m. -/
def admissibleK (m K : ℕ) := m ^ 2 < K ∧ Nat.Coprime K m

/-- The slopes in (9.2)–(9.3). Translation is the index of each letter. -/
def slope (m K : ℕ) (i : Fin m) : ℝ :=
  if i.val = 0 then -(m : ℝ) / K else if i.val = 1 then (m : ℝ) * K else m

/-- Exact affine action, in chronological order. -/
def act (K : ℕ) (w : Word m) (t : ℝ) :=
  w.foldl (fun x i => slope m K i * x + (i.val : ℝ)) t

/-- Linear coefficient of the composition. -/
def multiplier (K : ℕ) (w : Word m) := (w.map (slope m K)).prod

/-- The lifted triangular family of (9.1)–(9.3). -/
def lifts (m K : ℕ) (p : ℝ) : Family m 2 :=
  fun i => (|slope m K i| ^ (p - 1)) • !![slope m K i, (i.val : ℝ); 0, 1]

/-- One choice of length and constants for all numbers of levels and all initial t. -/
def steering (m K : ℕ) (u : ℝ) : Prop :=
  ∃ (n : ℕ) (c C : ℝ), 1 ≤ n ∧ 0 < c ∧ 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc (-1 : ℝ) 1, ∃ w : Word m,
      act K w t ∈ Icc (-1 : ℝ) 1 ∧ c * (m : ℝ) ^ (n*N) ≤ |multiplier K w| ∧
      n*N ≤ w.length ∧ (w.length : ℝ) ≤ (1+u) * n * N + C

/-- Convergence along the allowed integers, with a threshold for every positive error. -/
def alongK (m : ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K₀, ∀ K ≥ K₀, admissibleK m K → |f K - a| < ε

-- @group Steering Core Affine
/-- Proposition 9.1 and Lemma 9.2. One overhead works for both estimates at every p.
The constant in the order bound depends only on m. -/
def Claim.affineReturns : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ (C : ℝ) (K₀ : ℕ), 0 < C ∧ ∀ K ≥ K₀, admissibleK m K →
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ C * Real.log (Real.log K) / Real.log K ∧ steering m K u ∧
      ∀ p ∈ Icc (0 : ℝ) 1,
        let b := (m : ℝ) / K
        let A := lifts m K p
        L A = 1 ∧ max (b ^ p) ((m : ℝ) ^ (p-1)) ≤ F A ∧
          F A ≤ max (b ^ p) ((m : ℝ) ^ (-(1-p)/(1+u)))

/-- (9.6) and sharpness in Theorem C. The same sequence has the full gap profile. -/
def Claim.affineLimits : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    alongK m (fun K => F (lifts m K (Real.log m / Real.log K))) (1 / m) ∧
    alongK m (fun K => F (lifts m K (1/2))) (1 / Real.sqrt m) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, alongK m
      (fun K => let A := lifts m K ((1-s)/2 + s*(Real.log m / Real.log K))
                Real.log (L A / F A)) ((1+s) / 2 * Real.log m)

/-- §1, §9, Appendix A. Fixed maps and separation constant before the length
quantifier, for every positive exponent loss. -/
def Claim.preimageGrowth : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ →
    ∃ (K : ℕ) (c : ℝ), admissibleK m K ∧ 0 < c ∧
      ∀ N : ℕ, ∃ n > N, ∃ X : Finset ℝ, (m : ℝ)^((1-δ)*n) ≤ (X.card : ℝ) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → c * ((m : ℝ)^n)⁻¹ ≤ |x-y|) ∧
        ∀ x ∈ X, ∃ w : Word m, w.length = n ∧ ∀ t, act K w t = (m : ℝ)^n * (t-x)

/-- Lemma A.2. The dilation uses S^(2v) after T^u. The translation and length
bounds have one constant independent of the target and scale. -/
def Claim.adjustment : Prop :=
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K →
    let a := (m : ℝ) * K
    let b := (m : ℝ) / K
    (∀ D ε : ℝ, 1 < D → 0 < ε → ∃ C > (0 : ℝ), ∀ H₀ σ z : ℝ, 1 ≤ H₀ →
      σ ∈ Icc (1 / (D*H₀)) (D/H₀) → z ∈ Icc (1/D) D →
        ∃ u v : ℕ, |σ * b^(2*v) * a^u - z| < ε ∧
          |σ * b^(2*v) * (a^u - 1) / (a-1)| ≤ C ∧ (u : ℝ) + 2*v ≤ Real.log H₀ / Real.log a + C) ∧
    (∀ D ε : ℝ, 0 < D → 0 < ε → ∃ C : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∀ z ∈ Icc (-D) D, ∃ w : Word m, (∀ i ∈ w, i.val < 2) ∧ w.length ≤ C ∧ |act K w t - z| < ε)

-- @defs Net
/-- A set can extend outside the interval it approximates. -/
def net (Z : Set ℝ) (η R : ℝ) :=
  ∃ a : ℝ, ∀ t ∈ Icc a (a + η/2), ∃ z ∈ Z, |z-t| ≤ η/(50*R)

/-- The exponent loss of (A.1). -/
def delta (γ : ℝ) := γ ^ 2 / 1000

/-- The small scale η of (A.1). -/
def eta (γ R : ℝ) := R ^ (-γ / 4)

/-- Number of additional random translations in (A.1). -/
def stages (γ : ℝ) := ⌈Real.log (4 / delta γ) / Real.log (3/2)⌉₊

/-- X size, boundedness and separation in Lemma A.1. -/
def separatedX (X : Set ℝ) (M γ R : ℝ) :=
  X.Finite ∧ X ⊆ Icc (-M) M ∧ R ^ (1 - delta γ) ≤ (X.ncard : ℝ) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1/(M*R) ≤ |x-y|

/-- A probability supported on Y. Bounds on finite closed intervals imply the
same bounds for intervals with any choice of open ends. -/
def massY (Y : Set ℝ) (M γ R : ℝ) :=
  Y.Finite ∧ Y ⊆ Icc (-M) M ∧ (∃ y ∈ Y, ∃ z ∈ Y, 1/M ≤ |y-z|) ∧
  ∃ ν : ℝ → ℝ, (∀ y, 0 ≤ ν y) ∧ (∀ y ∉ Y, ν y = 0) ∧ (∑ᶠ y, ν y) = 1 ∧
    ∀ a b : ℝ, a ≤ b → (∑ᶠ y ∈ Icc a b, ν y) ≤ M * (b - a + R⁻¹) ^ γ

/-- Uniform independent dilations from coordinates on the unit cube. -/
def dilation (M γ R : ℝ) (u : Fin (stages γ + 1) → ℝ) (i : Fin (stages γ + 1)) :=
  (1 + u i) * (if i.val = 0 then 1 else eta γ R / (100*M*stages γ))

/-- All differences formed with independent choices of the Y digits. -/
def sumDigits (X Y : Set ℝ) (α : Fin k → ℝ) :=
  {z : ℝ | ∃ x ∈ X, ∃ y : Fin k → ℝ, (∀ i, y i ∈ Y) ∧ z = x - ∑ i, α i * y i}

/-- The good event in the cube. Product Lebesgue volume of the whole cube is one. -/
def goodNet (X Y : Set ℝ) (M γ R : ℝ) :=
  {u : Fin (stages γ + 1) → ℝ | (∀ i, u i ∈ Icc (0 : ℝ) 1) ∧
    net (sumDigits X Y (dilation M γ R u)) (eta γ R) R}

-- @group RandomNet Net
/-- Lemma A.1 and Appendix B. Both constants are uniform in X, Y and R. -/
def Claim.intervalNet : Prop :=
  ∀ M γ : ℝ, 2 ≤ M → 0 < γ → γ ≤ 1/2 →
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ X Y : Set ℝ,
      separatedX X M γ R → massY Y M γ R →
        MeasurableSet (goodNet X Y M γ R) ∧
        ENNReal.ofReal (1 - C * R ^ (-delta γ / 2)) ≤ MeasureTheory.volume (goodNet X Y M γ R)

-- @defs Digits
/-- Balanced block preimages of zero in (A.4). -/
def preimages (m K h n : ℕ) : Set ℝ :=
  {x | ∃ W : List (Word m), W.length * h = n ∧
    (∀ w ∈ W, w.length = h ∧ ∀ i, w.count i = h/m) ∧ act K W.flatten x = 0}

/-- Common ratio of the two contracting five-letter maps. -/
def contraction (m K : ℕ) : ℝ := (m : ℝ) * K * ((m : ℝ)/K) ^ 4

/-- Exponent corresponding to fair binary choices. -/
def exponent (m K : ℕ) := Real.log 2 / Real.log (1 / contraction m K)

/-- Number of five-letter groups before level j. -/
def depth (q R : ℝ) (j : ℕ) : ℕ := ⌊j * Real.log R / Real.log (1/q)⌋₊

/-- All independently chosen contraction digits of (A.6) at one level. -/
def digitsAt (m K : ℕ) (R : ℝ) (j : ℕ) : Set ℝ :=
  let q := contraction m K
  let c := R^j * q^(depth q R j)
  {v | ∃ x : ℕ → ℝ, (∀ i, x i = ((m : ℝ)/K)^4 ∨ x i = 1) ∧
    v = c * ∑ i ∈ Finset.range (depth q R (j+1) - depth q R j), q^i * x i}

/-- The balanced multinomial coefficient meets the required lower bound. -/
def blockSize (m K h : ℕ) :=
  0 < h ∧ 2*m ∣ h ∧
    (m : ℝ) ^ ((1 - delta (exponent m K))*h) * (Nat.factorial (h/m) : ℝ)^m ≤ Nat.factorial h

-- @group Digits Core Affine Net Digits
/-- Lemma A.3. The lower bound includes the full separation K^(-h)/R. -/
def Claim.manyPreimages : Prop :=
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    (∃ h, blockSize m K h) ∧
    ∀ h, blockSize m K h → ∀ n : ℕ, 0 < n → h ∣ n →
      let X := preimages m K h n
      let R := (m : ℝ)^n
      separatedX X ((K : ℝ)^h) (exponent m K) R ∧
      ∀ x ∈ X, ∃ w : Word m, w.length = n ∧ ∀ t, act K w t = R * (t-x)

/-- Lemma A.4. The same constant works for every level of every return.
The Y choices can be realized independently by words of the stated length. -/
def Claim.levelSets : Prop :=
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    ∀ h, blockSize m K h → ∃ (M : ℝ) (n₀ : ℕ), 2 ≤ M ∧
    ∀ n ≥ n₀, h ∣ n →
      let R := (m : ℝ)^n
      let q := contraction m K
      separatedX (preimages m K h n) M (exponent m K) R ∧
      (∀ j, massY (digitsAt m K R j) M (exponent m K) R) ∧
      ∀ (N : ℕ) (y : Fin N → ℝ), (∀ j, y j ∈ digitsAt m K R j.val) →
        ∃ w : Word m, w.length = 5 * depth q R N ∧
          ∀ t, act K w t = q^(depth q R N) * t + ∑ j, (R^j.val)⁻¹ * y j

/-- Lemma A.5. The dilation and the digit sets are fixed before the choices.
The exceptional levels can be an arbitrary subset. -/
def Claim.exceptionalLevels : Prop :=
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    ∃ C R₀ : ℝ, 1 ≤ C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ (N : ℕ) (E : Finset (Fin N)),
      ∃ (s : ℝ) (Z : Fin N → Set ℝ), 1 ≤ R^N * s ∧ R^N * s ≤ C ∧
        (∀ j, Z j ⊆ Icc (-C) C ∧ (j ∉ E → Z j = {0}) ∧
          (j ∈ E → net (Z j) (eta (exponent m K) R) R)) ∧
        ∀ z : Fin N → ℝ, (∀ j, z j ∈ Z j) →
          ∃ w : Word m, (∀ t, act K w t = s*t + ∑ j, (R^j.val)⁻¹ * z j) ∧
            (w.length : ℝ) ≤ N * (Real.log R / Real.log ((K : ℝ)/m) + C) + C * E.card * Real.log R

-- @group ReturnExponent Core Shape Scaling Blocks Meter
/-- Lemma 3.1 and its bounded-trajectory assertion. The displayed lower bound
also asks for every real exponent N ≥ 1, without a discrete length convention.
Rate one is actually bounded for each initial state, with a signal chosen for it. -/
def Claim.returnExponent : Prop :=
  ∀ (m : ℕ) (G : Family m 4) (f g : Vec 4), integral G →
    (∀ j, ∃ a : ℤ, f j = a) → (∀ j, ∃ a : ℤ, g j = a) → dotProduct g f = 1 →
    let A := meter G f g
    (∀ x, ∃ σ C, 0 < C ∧ boundedAt A eucl 1 C σ x) ∧
    ∀ N : ℝ, 1 ≤ N → (∀ w, (2 : ℝ) ^ w.length ≤ |coeff G f g w| ^ N) →
      (2 : ℝ) ^ (1 / (N + 1)) ≤ L A

-- @end
end Feedback
end
