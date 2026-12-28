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
# Feedback rates · Rates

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

/-- §1 (1.1)–(1.2), §2. Both infima have nonempty domains in every norm.
The common-signal rate is unchanged if its constant may depend on the state. -/
theorem rates :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (commonRates A N).Nonempty ∧ (∀ x, (pointRates A N x).Nonempty) ∧
    IsGLB (commonRates A N) (L A) ∧
    IsGLB {r | 0 < r ∧ ∃ σ, ∀ x, ∃ C > 0, boundedAt A N r C σ x} (L A) ∧
    IsLUB {v | ∃ x : Vec d, x ≠ 0 ∧ v = sInf (pointRates A N x)} (F A) ∧
    0 ≤ F A ∧ F A ≤ L A := by
  sorry

/-- §1–2. The norm and finite extrema in the formulas really exist.
The operator supremum also gives the maximum after taking any positive length root. -/
theorem extrema :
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
          {a | ∃ w : Word m, w.length = n ∧ a = N ((prod A w).mulVec x)} v} (ballRadius A N n) := by
  sorry

/-- (1.1), (2.1)–(2.3). Limits, both orders of optimization and spectral radii. -/
theorem wordFormulas :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    Tendsto (fun n => root n (minOp A N n)) atTop (𝓝 (L A)) ∧
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (op N (prod A w))} (L A) ∧
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (rho (prod A w))} (L A) ∧
    IsGreatest {r | ∃ x, N x = 1 ∧ r = sInf {u | ∃ w : Word m, w ≠ [] ∧
      u = root w.length (N ((prod A w).mulVec x))}} (F A) ∧
    Tendsto (fun n => root n (ballRadius A N n)) atTop (𝓝 (F A)) ∧
    IsGLB {r | ∃ n > 0, r = root n (ballRadius A N n)} (F A) := by
  sorry

/-- Lemma 2.1. A strict test, finite subcover and uniform control at all times. -/
theorem finiteCover :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    ∀ r : ℝ, 0 < r →
      (F A < r ↔ ∀ x, N x = 1 → ∃ w : Word m, w ≠ [] ∧
        N ((prod A w).mulVec x) < r ^ w.length) ∧
      (F A < r ↔ ∃ W : Finset (Word m), (∀ w ∈ W, w ≠ []) ∧
        ∀ x, N x = 1 → ∃ w ∈ W, N ((prod A w).mulVec x) < r ^ w.length) ∧
      (F A < r ↔ ∃ n ≥ 1, covers A N r n) ∧
      (F A < r → ∃ s ∈ Ioo 0 r, ∃ C > 0, ∀ x, ∃ σ, boundedAt A N s C σ x) := by
  sorry

/-- Theorem A, geometric part. One direction works for every nonempty word. -/
theorem equalityWitness :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (F A = L A ↔ ∃ x, missed A N (L A) x) ∧
    (L A = 0 → F A = 0 ∧ ∀ x, N x = 1 → missed A N (L A) x) := by
  sorry

/-- §2. Pointwise and common convergence for every positive scaling. -/
theorem scaledConvergence :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    ∀ r : ℝ, 0 < r → (F A < r ↔ ∀ x, ∃ σ, decays A N r σ x) ∧
      (L A < r ↔ ∃ σ, ∀ x, decays A N r σ x) := by
  sorry

/-- §2. Common scaling for comparison, including systems with a zero rate. -/
theorem commonScale :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (∀ s : ℝ, 0 < s → F (s • A) = s * F A ∧ L (s • A) = s * L A) ∧
    (F A < L A ↔ ∃ r > 0, (∀ x, ∃ σ, decays A N r σ x) ∧
      ¬ ∃ σ, ∀ x, decays A N r σ x) := by
  sorry

/-- §2. Upper semicontinuity in an indexed tuple and Borel stationary feedback. -/
theorem stationary :
  ∀ (m d : ℕ), 0 < m → 0 < d → UpperSemicontinuous (F (m := m) (d := d)) ∧
    ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N → ∀ r > F A,
      ∃ π : Vec d → Fin m, Measurable π ∧
        (∀ (c : ℝ), c ≠ 0 → ∀ x, x ≠ 0 → π (c • x) = π x) ∧
        ∃ C > 0, ∀ x n, N (closedLoop A π x n) ≤ C * r ^ n * N x := by
  sorry

/-- §1, §6–8. Simultaneous similarity, signs and relabelling.
Any indexing with the same image gives the same two rates. -/
theorem coordinates :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (∀ (B : Family m d) (P : Mat d), P.det ≠ 0 → (∀ i, P * A i = B i * P) →
      F A = F B ∧ L A = L B) ∧
    (∀ s : Fin m → ℝ, (∀ i, |s i| = 1) → F (fun i => s i • A i) = F A ∧
      L (fun i => s i • A i) = L A) ∧
    (∀ (k : ℕ) (B : Family k d), Set.range A = Set.range B → F A = F B ∧ L A = L B) := by
  sorry

/-- §2.1. Invariance away from zero, rank one in the closure and zero products. -/
theorem invariant :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (0 < L A →
      (F A = L A ↔ ∃ S : Set (Vec d), S.Nonempty ∧ IsClosed S ∧
        (∃ c > 0, ∀ x ∈ S, c ≤ eucl x) ∧
        ∀ i x, x ∈ S → (L A)⁻¹ • (A i).mulVec x ∈ S) ∧
      (∀ P ∈ closure {M | ∃ w : Word m, M = (L A ^ w.length)⁻¹ • prod A w},
        Matrix.rank P = 1 → F A = L A)) ∧
    ((∃ w : Word m, w ≠ [] ∧ Matrix.rank (prod A w) = 1) → F A = L A) ∧
    ((∃ w : Word m, w ≠ [] ∧ prod A w = 0) → F A = 0 ∧ L A = 0) := by
  sorry

/-- §2.1. A common invariant proper cone suffices, including the positive orthant. -/
theorem cone :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (∀ K : Set (Vec d), IsClosed K → Convex ℝ K → (interior K).Nonempty →
      (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) →
      (∀ x ∈ K, -x ∈ K → x = 0) → (∀ i x, x ∈ K → (A i).mulVec x ∈ K) →
      F A = L A) ∧ ((∀ i j l, 0 ≤ A i j l) → F A = L A) := by
  sorry

end Feedback
end
