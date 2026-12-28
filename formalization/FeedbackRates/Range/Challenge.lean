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
# Feedback rates · Range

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

/-- Nonnegative nth root, used for positive lengths. -/
def root (n : ℕ) (x : ℝ) : ℝ := x ^ (1 / (n : ℝ))

/-- Exact rational entries, interpreted in the reals. -/
def rational (A : Family m d) : Prop := ∀ i j l, ∃ q : ℚ, A i j l = q

/-- Every mode is upper triangular. -/
def upper (A : Family m d) : Prop := ∀ i j l, l < j → A i j l = 0

/-- Every mode is invertible. -/
def regular (A : Family m d) : Prop := ∀ i, (A i).det ≠ 0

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

/-- Proposition 4.1. Projective growth, joint spectral radius and strict estimate. -/
theorem volumeBound :
  ∀ (m d : ℕ), 0 < m → 2 ≤ d → ∀ A : Family m d, 0 < L A →
    ∃ h M : ℝ, Tendsto (fun n => root n (classes A n)) atTop (𝓝 h) ∧
      Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) ∧
      1 ≤ h ∧ h ≤ m ∧ L A ≤ M ∧ L A / h ≤ F A ∧
      (F A < L A →
        let D := max 1 (Real.log (M / L A) / Real.log (L A / F A))
        L A / F A ≤ h ^ (D / (1 + D)) ∧ 1 < h) := by
  sorry

/-- Proposition 4.1. Every asymptotically optimal sequence has the same second root. -/
theorem secondLimit :
  ∀ (m d : ℕ), 0 < m → 2 ≤ d → ∀ A : Family m d, 0 < L A → F A < L A →
    ∀ w : ℕ → Word m, Tendsto (fun j => (w j).length) atTop atTop →
    Tendsto (fun j => root (w j).length (op eucl (prod A (w j)))) atTop (𝓝 (L A)) →
    Tendsto (fun j => root (w j).length (second (prod A (w j)))) atTop (𝓝 (L A)) := by
  sorry

/-- §4. A sequence with a fixed mode count can have varying dimensions. -/
theorem largeAdvantage :
  ∀ m : ℕ, 2 ≤ m →
    (∀ d : ℕ, 2 ≤ d → ∀ (A : Family m d) (M : ℝ), 0 < L A →
      Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) →
      let x := Real.log (L A / F A)
      Real.log m / 2 < x → x ^ 2 / (Real.log m - x) ≤ Real.log (M / L A)) ∧
    (∀ (d : ℕ → ℕ) (A : (j : ℕ) → Family m (d j)) (M : ℕ → ℝ),
      (∀ j, 0 < d j ∧ 0 < L (A j) ∧
        Tendsto (fun n => root n (maxOp (A j) n)) atTop (𝓝 (M j))) →
      Tendsto (fun j => L (A j) / F (A j)) atTop (𝓝 (m : ℝ)) →
      Tendsto (fun j => M j / L (A j)) atTop atTop) := by
  sorry

/-- §4. Commuting modes, and the volume bound under invertibility. -/
theorem commutingAndDet :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    ((∀ i j, Commute (A i) (A j)) → F A = L A) ∧
    (regular A → (∑ i, |(A i).det|⁻¹) ^ (-(1 : ℝ) / d) ≤ F A) := by
  sorry

/-- Corollary 4.2. Planar determinant modulus one. A singular planar mode gives equality. -/
theorem planarUnit :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2,
    (unimod B → 1 ≤ L B ∧ (F B < L B ↔ F B < 1) ∧
      (F B < L B → L B = 1 ∧ (Real.sqrt m)⁻¹ ≤ F B)) ∧
    (¬ regular B → F B = L B) := by
  sorry

/-- Theorem B. The zero boundaries coincide and the upper endpoint is excluded. -/
theorem strictEndpoint :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (F A = 0 ↔ L A = 0) ∧
    (0 < L A → 0 < F A ∧ 1 ≤ L A / F A ∧ (2 ≤ m → L A / F A < m)) ∧
    (m = 1 ∨ d = 1 → F A = L A) := by
  sorry

/-- Theorem B. Every value for exact mode and dimension counts, including degeneracy. -/
theorem range :
  ∀ (m d : ℕ), 0 < m → 0 < d →
    (m = 1 ∨ d = 1 → values m d (fun _ => True) = {1}) ∧
    (2 ≤ m → 2 ≤ d →
      values m d (fun _ => True) = Ico 1 (m : ℝ) ∧
      values m d (fun A => regular A ∧ upper A ∧ L A = 1) = Ico 1 (m : ℝ) ∧
      closure (values m d (fun A => rational A ∧ L A = 1)) = Icc 1 (m : ℝ) ∧
      closure (values m d (fun A => rational A ∧ regular A ∧ upper A ∧ L A = 1)) =
        Icc 1 (m : ℝ)) := by
  sorry

/-- Theorem B and §9. Real and rational planar suprema. No attainment is asserted. -/
theorem planarSup :
  ∀ m : ℕ, 2 ≤ m →
    IsLUB (values m 2 unimod) (Real.sqrt m) ∧
    IsLUB (values m 2 (fun A => rational A ∧ unimod A)) (Real.sqrt m) ∧
    IsLUB (values m 2 (fun A => rational A ∧ unimod A ∧ L A = 1)) (Real.sqrt m) := by
  sorry

/-- Example 2.2. The full one-parameter family. -/
theorem signedPair :
  ∀ s : ℝ, 1 < s → s ^ 3 ≤ 2 →
    let A := duo !![-s ^ 2, (s ^ 4)⁻¹; 0, (s ^ 4)⁻¹] !![-s⁻¹, 0; 0, s ^ 2]
    L A = 1 ∧ F A = s⁻¹ := by
  sorry

end Feedback
end
