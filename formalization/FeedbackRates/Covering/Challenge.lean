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
# Feedback rates · Covering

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

/-- Letters are recorded from the first step to the last. -/
abbrev Word (m : ℕ) := List (Fin m)

/-- K ranges through the large integers coprime to a fixed m. -/
def admissibleK (m K : ℕ) := m ^ 2 < K ∧ Nat.Coprime K m

/-- The slopes in (9.2)–(9.3). Translation is the index of each letter. -/
def slope (m K : ℕ) (i : Fin m) : ℝ :=
  if i.val = 0 then -(m : ℝ) / K else if i.val = 1 then (m : ℝ) * K else m

/-- Exact affine action, in chronological order. -/
def act (K : ℕ) (w : Word m) (t : ℝ) :=
  w.foldl (fun x i => slope m K i * x + (i.val : ℝ)) t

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

/-- Lemma A.1 and Appendix B. Both constants are uniform in X, Y and R. -/
theorem intervalNet :
  ∀ M γ : ℝ, 2 ≤ M → 0 < γ → γ ≤ 1/2 →
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ X Y : Set ℝ,
      separatedX X M γ R → massY Y M γ R →
        MeasurableSet (goodNet X Y M γ R) ∧
        ENNReal.ofReal (1 - C * R ^ (-delta γ / 2)) ≤ MeasureTheory.volume (goodNet X Y M γ R) := by
  sorry

/-- Lemma A.3. The lower bound includes the full separation K^(-h)/R. -/
theorem manyPreimages :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    (∃ h, blockSize m K h) ∧
    ∀ h, blockSize m K h → ∀ n : ℕ, 0 < n → h ∣ n →
      let X := preimages m K h n
      let R := (m : ℝ)^n
      separatedX X ((K : ℝ)^h) (exponent m K) R ∧
      ∀ x ∈ X, ∃ w : Word m, w.length = n ∧ ∀ t, act K w t = R * (t-x) := by
  sorry

/-- Lemma A.4. The same constant works for every level of every return.
The Y choices can be realized independently by words of the stated length. -/
theorem levelSets :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    ∀ h, blockSize m K h → ∃ (M : ℝ) (n₀ : ℕ), 2 ≤ M ∧
    ∀ n ≥ n₀, h ∣ n →
      let R := (m : ℝ)^n
      let q := contraction m K
      separatedX (preimages m K h n) M (exponent m K) R ∧
      (∀ j, massY (digitsAt m K R j) M (exponent m K) R) ∧
      ∀ (N : ℕ) (y : Fin N → ℝ), (∀ j, y j ∈ digitsAt m K R j.val) →
        ∃ w : Word m, w.length = 5 * depth q R N ∧
          ∀ t, act K w t = q^(depth q R N) * t + ∑ j, (R^j.val)⁻¹ * y j := by
  sorry

/-- Lemma A.5. The dilation and the digit sets are fixed before the choices.
The exceptional levels can be an arbitrary subset. -/
theorem exceptionalLevels :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    ∃ C R₀ : ℝ, 1 ≤ C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ (N : ℕ) (E : Finset (Fin N)),
      ∃ (s : ℝ) (Z : Fin N → Set ℝ), 1 ≤ R^N * s ∧ R^N * s ≤ C ∧
        (∀ j, Z j ⊆ Icc (-C) C ∧ (j ∉ E → Z j = {0}) ∧
          (j ∈ E → net (Z j) (eta (exponent m K) R) R)) ∧
        ∀ z : Fin N → ℝ, (∀ j, z j ∈ Z j) →
          ∃ w : Word m, (∀ t, act K w t = s*t + ∑ j, (R^j.val)⁻¹ * z j) ∧
            (w.length : ℝ) ≤ N * (Real.log R / Real.log ((K : ℝ)/m) + C) + C * E.card * Real.log R := by
  sorry

end Feedback
end
