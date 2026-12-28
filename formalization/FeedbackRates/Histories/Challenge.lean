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
# Feedback rates · Histories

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

/-- Nonnegative nth root, used for positive lengths. -/
def root (n : ℕ) (x : ℝ) : ℝ := x ^ (1 / (n : ℝ))

/-- Integer entries, interpreted in the reals. -/
def integral (A : Family m d) : Prop := ∀ i j l, ∃ z : ℤ, A i j l = z

/-- A and all scalar coordinates share the same letter at each step. -/
def extend (A : Family m d) (r : Fin m → Fin k → ℝ) : Family m (d + k) :=
  fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (A i) 0 0 (Matrix.diagonal (r i)))

/-- A signed integer in redundant, total natural-number notation. -/
def integer (n : ℕ) : ℤ := (n.unpair.1 : ℤ) - n.unpair.2

/-- Exact fraction. The denominator is stored one less than its positive value. -/
def rat (n : ℕ) : ℚ := (integer n.unpair.1 : ℚ) / ((n.unpair.2 : ℚ) + 1)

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

/-- A mode and its row and column. -/
abbrev Slot (m d : ℕ) := Fin m × Fin d × Fin d

/-- Change exactly the specified position. -/
def put (A : Family m d) (u : Slot m d) (t : ℝ) : Family m d :=
  fun i => Matrix.of fun j l => if (i, j, l) = u then t else A i j l

/-- All integer values of one entry of a fixed family, in exact input notation. -/
def intSlice (A : Family m d) (u : Slot m d) (z : Input) : Prop :=
  ∃ t : ℤ, presents (put A u t) z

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

/-- Lemma 3.1. No restriction on the length of a run, including the empty run. -/
theorem returnBounds :
  ∀ (m : ℕ) (G : Family m 4) (f g : Vec 4), integral G →
    (∀ j, ∃ a : ℤ, f j = a) → (∀ j, ∃ a : ℤ, g j = a) → dotProduct g f = 1 →
    let A := meter G f g
    F A = 1 ∧
    (∀ w, L A ≤ root (w.length + 1) (max 2 |coeff G f g w|)) ∧
    ∀ n : ℕ, 1 ≤ n → (∀ w, 2 ^ w.length ≤ |coeff G f g w| ^ n) → root (n + 1) 2 ≤ L A := by
  sorry

/-- §3.2 (3.3)–(3.5). The compiler is part of the claim. Every successful initial
segment of the computation has one history, of at least that length. The reset can be
used only once in a matching word. The finite and infinite cases determine L exactly. -/
theorem historyCompiler :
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
      (¬ total e → ∃ n, IsGreatest (insert 1 (List.length '' S)) n ∧ L A = root (n+1) 2) := by
  sorry

/-- §3.3 (3.6). Shared leaf positions, control of both radii at bit times,
and one total compiler for every valid tuple of size at least three. -/
theorem bitCode :
  (∀ (k d : ℕ), 0 < k → 0 < d → ∀ A : Family (k+2) d,
    Function.Injective (prefixPair A) ∧
    (integral A → integral (prefixPair A)) ∧
    (∀ (q : Fin (k+1)) (j l : Fin d) (t : ℝ),
      prefixPair (put A (q.castSucc,j,l) t) = put (prefixPair A) (leafSlot q j l) t) ∧
    (F A = 1 → F (prefixPair A) = 1 ∧ root (k+1) (L A) ≤ L (prefixPair A) ∧
      (L A = 1 ↔ L (prefixPair A) = 1))) ∧
  ∃ f : Input → Input, Computable f ∧
    ∀ (k d : ℕ), 0 < k → ∀ (A : Family (k+2) d) z, presents A z →
      presents (prefixPair A) (f z) := by
  sorry

/-- §3.3. Before binary encoding the open rates are exactly 1 and √2.
In the binary construction the lower bound suffices, including the boundary separation. -/
theorem separatedSlots :
  ∃ k : ℕ, 3 ≤ k ∧ separatedSlot k 5 (Real.sqrt 2) ∧
    separatedSlot 2 (5 * (k-1)) (root (2 * (k-1)) 2) ∧
    ∃ (A : Family k 5) (u : Slot k 5) (f : ℕ → Input), integral A ∧ Computable f ∧
      ∀ e, intSlice A u (f e) ∧ F (read (f e)) = 1 ∧
        (halt e → L (read (f e)) = 1) ∧ (¬ halt e → L (read (f e)) = Real.sqrt 2) := by
  sorry

/-- Lemma 3.1 and its bounded-trajectory assertion. The displayed lower bound
also asks for every real exponent N ≥ 1, without a discrete length convention.
Rate one is actually bounded for each initial state, with a signal chosen for it. -/
theorem returnExponent :
  ∀ (m : ℕ) (G : Family m 4) (f g : Vec 4), integral G →
    (∀ j, ∃ a : ℤ, f j = a) → (∀ j, ∃ a : ℤ, g j = a) → dotProduct g f = 1 →
    let A := meter G f g
    (∀ x, ∃ σ C, 0 < C ∧ boundedAt A eucl 1 C σ x) ∧
    ∀ N : ℝ, 1 ≤ N → (∀ w, (2 : ℝ) ^ w.length ≤ |coeff G f g w| ^ N) →
      (2 : ℝ) ^ (1 / (N + 1)) ≤ L A := by
  sorry

end Feedback
end
