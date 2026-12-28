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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

/-!
# Shared notation for proofs

SPDX-License-Identifier: Apache-2.0

The independent projections define many of the same constants and cannot be
imported together. This module collects the definition blocks of the frozen
Statement.lean verbatim in a separate namespace. It contains no claims.
Each application in a Solution is checked against its own statement by Lean.
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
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

/-- Nonnegative nth root, used for positive lengths. -/
def root (n : ℕ) (x : ℝ) : ℝ := x ^ (1 / (n : ℝ))

/-- Vectors missed by all strict contractions at threshold r. -/
def missed (A : Family m d) (N : Vec d → ℝ) (r : ℝ) (x : Vec d) : Prop :=
  N x = 1 ∧ ∀ w : Word m, w ≠ [] → r ^ w.length ≤ N ((prod A w).mulVec x)

/-- A single finite length bound on all the words covering the sphere. -/
def covers (A : Family m d) (N : Vec d → ℝ) (r : ℝ) (n : ℕ) : Prop :=
  ∀ x, N x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ n ∧
    N ((prod A w).mulVec x) < r ^ w.length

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

/-- Read a square pair in the size carried by the record. -/
def suppliedPair (z : Input) := pairAt z.2.1 z

/-- The promise identifies neither critical index to the algorithm. -/
def criticalData (z : Input) :=
  pairData z.2.1 z ∧ ∃ a b, critical (suppliedPair z) a b

/-- Positive diagonals in dimension three. The two letters need not be different. -/
def orderThree (z : Input) := pairData 3 z ∧ positiveTri (pairAt 3 z)

/-- The strict, exactly two critical indices promise of Theorem 7.7. -/
def threeSeparated (z : Input) := orderThree z ∧ criticalData z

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

end FeedbackProof
end
