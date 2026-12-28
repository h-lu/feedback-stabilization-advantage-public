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
# Feedback rates · Ray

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

/-- Exact rational entries, interpreted in the reals. -/
def rational (A : Family m d) : Prop := ∀ i j l, ∃ q : ℚ, A i j l = q

/-- Integer entries, interpreted in the reals. -/
def integral (A : Family m d) : Prop := ∀ i j l, ∃ z : ℤ, A i j l = z

/-- Every mode is invertible. -/
def regular (A : Family m d) : Prop := ∀ i, (A i).det ≠ 0

/-- Determinants may have either sign. -/
def unimod (A : Family m d) : Prop := ∀ i, |(A i).det| = 1

/-- Family obtained by selecting two modes in a specified order. -/
def duo (P Q : Mat d) : Family 2 d := ![P, Q]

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

/-- Theorem 5.1. The same normalized family is used in both cost functions. -/
theorem costCriterion :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ((∃ c, F (scale B c) < L (scale B c)) ↔ F B < 1) ∧
    ∀ c : Fin m → ℝ,
      IsGreatest (Kdir B c '' {x | eucl x = 1}) (K B c) ∧
      (F (scale B c) < L (scale B c) ↔ K B c < H B c) ∧
      (F (scale B c) < L (scale B c) →
        K B c = ↑(Real.log (F (scale B c))) ∧ H B c = ↑(Real.log (L (scale B c)))) := by
  sorry

/-- (5.3). Any finite cover of the given quality gives this penalty bound. -/
theorem penalty :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (k : ℕ) (δ : ℝ), 0 ≤ δ → δ < 1 →
    (∀ x, eucl x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ k ∧
      eucl ((prod B w).mulVec x) ≤ δ) →
    ∀ (c : Fin m → ℝ) (D : ℝ), (∀ i, 4 * k / (1 - δ) * |c i| ≤ D) →
      H B c = sInf {u : EReal | ∃ w : Word m, w ≠ [] ∧
        u = ↑((cost c w + D * distortion B w) / w.length)} := by
  sorry

/-- Theorem C, interval and §5.2 transition formula. Positive infinity is allowed.
A finite endpoint always has equality. The two tests use one and the same word. -/
theorem transition :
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
          directional B x w + t * (cost c w - (w.length : ℝ) * h) < 0)) := by
  sorry

/-- Theorem C. The coefficient includes the cases s = 0 and s = t. -/
theorem rayBound :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (c : Fin m → ℝ) (s t : ℝ), 0 ≤ s → s ≤ t → 0 < t → 0 < gap B c t →
      ell B c s = s / t * ell B c t ∧
      (1 + s / t) / 2 * gap B c t ≤ gap B c s := by
  sorry

/-- Theorem C, sharpness for every ratio and mode count. (9.7) even gives integer data
at the positive end. Rescaling c allows any specified t, with no rationality imposed at s. -/
theorem raySharp :
  ∀ m : ℕ, 2 ≤ m → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ (B : Family m 2) (c : Fin m → ℝ), unimod B ∧ Function.Injective B ∧
      Function.Injective (ray B c t) ∧ rational (ray B c t) ∧ integral (ray B c t) ∧
      0 < gap B c t ∧ gap B c (u * t) < ((1 + u) / 2 + ε) * gap B c t := by
  sorry

/-- §5.2. Product comparison along the full line of costs. -/
theorem rayContinuity :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (c : Fin m → ℝ) (s t : ℝ),
      let C := sSup (Set.range fun i => |c i|)
      |ell B c s - ell B c t| ≤ C * |s - t| ∧
      |Real.log (F (ray B c s)) - Real.log (F (ray B c t))| ≤ C * |s - t| := by
  sorry

/-- §5.2. Irrational rotation as the cheaper normalized letter, in any such metric. -/
theorem rotationThreshold :
  ∀ (B : Family 2 2) (G : Mat 2), unimod B → infiniteRotation G (B 0) →
    ∀ u : ℝ, 0 ≤ u →
      let A := duo (B 0) (Real.exp u • B 1)
      L A = 1 ∧ (F A < L A ↔ u < Real.log (op (metricNorm G) (B 1))) := by
  sorry

/-- §5.2. Rational recognition, explicit metric, computation of the threshold and exact decision. -/
theorem rotationAlgorithm :
  (∀ A : Family 2 2, rational A → regular A → 0 < (A 0).det →
    (traceTest (A 0) ↔ ∃ G, infiniteRotation G (normal A 0)) ∧
    (traceTest (A 0) → infiniteRotation (ellipticMetric (A 0)) (normal A 0))) ∧
  let D := fun z => invPair z ∧ traceTest (plane z 0) ∧ costs (plane z) 0 ≤ costs (plane z) 1
  decides D planeStrict ∧ approximable D
    (fun z => Real.log (op (metricNorm (ellipticMetric (plane z 0))) (normal (plane z) 1))) := by
  sorry

end Feedback
end
