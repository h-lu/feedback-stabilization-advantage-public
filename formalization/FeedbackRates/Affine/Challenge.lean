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
# Feedback rates · Affine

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

/-- Proposition 9.1 and Lemma 9.2. One overhead works for both estimates at every p.
The constant in the order bound depends only on m. -/
theorem affineReturns :
  ∀ m : ℕ, 2 ≤ m → ∃ (C : ℝ) (K₀ : ℕ), 0 < C ∧ ∀ K ≥ K₀, admissibleK m K →
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ C * Real.log (Real.log K) / Real.log K ∧ steering m K u ∧
      ∀ p ∈ Icc (0 : ℝ) 1,
        let b := (m : ℝ) / K
        let A := lifts m K p
        L A = 1 ∧ max (b ^ p) ((m : ℝ) ^ (p-1)) ≤ F A ∧
          F A ≤ max (b ^ p) ((m : ℝ) ^ (-(1-p)/(1+u))) := by
  sorry

/-- (9.6) and sharpness in Theorem C. The same sequence has the full gap profile. -/
theorem affineLimits :
  ∀ m : ℕ, 2 ≤ m →
    alongK m (fun K => F (lifts m K (Real.log m / Real.log K))) (1 / m) ∧
    alongK m (fun K => F (lifts m K (1/2))) (1 / Real.sqrt m) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, alongK m
      (fun K => let A := lifts m K ((1-s)/2 + s*(Real.log m / Real.log K))
                Real.log (L A / F A)) ((1+s) / 2 * Real.log m) := by
  sorry

/-- §1, §9, Appendix A. Fixed maps and separation constant before the length
quantifier, for every positive exponent loss. -/
theorem preimageGrowth :
  ∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ →
    ∃ (K : ℕ) (c : ℝ), admissibleK m K ∧ 0 < c ∧
      ∀ N : ℕ, ∃ n > N, ∃ X : Finset ℝ, (m : ℝ)^((1-δ)*n) ≤ (X.card : ℝ) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → c * ((m : ℝ)^n)⁻¹ ≤ |x-y|) ∧
        ∀ x ∈ X, ∃ w : Word m, w.length = n ∧ ∀ t, act K w t = (m : ℝ)^n * (t-x) := by
  sorry

/-- Lemma A.2. The dilation uses S^(2v) after T^u. The translation and length
bounds have one constant independent of the target and scale. -/
theorem adjustment :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K →
    let a := (m : ℝ) * K
    let b := (m : ℝ) / K
    (∀ D ε : ℝ, 1 < D → 0 < ε → ∃ C > (0 : ℝ), ∀ H₀ σ z : ℝ, 1 ≤ H₀ →
      σ ∈ Icc (1 / (D*H₀)) (D/H₀) → z ∈ Icc (1/D) D →
        ∃ u v : ℕ, |σ * b^(2*v) * a^u - z| < ε ∧
          |σ * b^(2*v) * (a^u - 1) / (a-1)| ≤ C ∧ (u : ℝ) + 2*v ≤ Real.log H₀ / Real.log a + C) ∧
    (∀ D ε : ℝ, 0 < D → 0 < ε → ∃ C : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∀ z ∈ Icc (-D) D, ∃ w : Word m, (∀ i ∈ w, i.val < 2) ∧ w.length ≤ C ∧ |act K w t - z| < ε) := by
  sorry

end Feedback
end
