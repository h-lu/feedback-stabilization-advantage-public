module

public import FeedbackRates.Histories.Statement
public import FeedbackRates.Proofs.MeterBounded
public import FeedbackRates.Proofs.BinaryRecord
public import FeedbackRates.Proofs.HistoryCompiler
public import FeedbackRates.Proofs.SeparatedSlots

/-!
# Feedback rates · Histories

Haibo Lu, *When does state feedback improve the rate of a linear switched system?*
Proofs for the frozen R3 statements.
Generated from Statement.lean. Original Lean source licensed under Apache-2.0.
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace Feedback
variable {m d k : ℕ}

/-- Lemma 3.1. No restriction on the length of a run, including the empty run. -/
theorem returnBounds :
  ∀ (m : ℕ) (G : Family m 4) (f g : Vec 4), integral G →
    (∀ j, ∃ a : ℤ, f j = a) → (∀ j, ∃ a : ℤ, g j = a) → dotProduct g f = 1 →
    let A := meter G f g
    F A = 1 ∧
    (∀ w, L A ≤ root (w.length + 1) (max 2 |coeff G f g w|)) ∧
    ∀ n : ℕ, 1 ≤ n → (∀ w, 2 ^ w.length ≤ |coeff G f g w| ^ n) → root (n + 1) 2 ≤ L A := by
  exact FeedbackProof.prove_returnBounds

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
  exact FeedbackProof.prove_historyCompiler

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
  exact FeedbackProof.prove_bitCode

/-- §3.3. Before binary encoding the open rates are exactly 1 and √2.
In the binary construction the lower bound suffices, including the boundary separation. -/
theorem separatedSlots :
  ∃ k : ℕ, 3 ≤ k ∧ separatedSlot k 5 (Real.sqrt 2) ∧
    separatedSlot 2 (5 * (k-1)) (root (2 * (k-1)) 2) ∧
    ∃ (A : Family k 5) (u : Slot k 5) (f : ℕ → Input), integral A ∧ Computable f ∧
      ∀ e, intSlice A u (f e) ∧ F (read (f e)) = 1 ∧
        (halt e → L (read (f e)) = 1) ∧ (¬ halt e → L (read (f e)) = Real.sqrt 2) := by
  exact FeedbackProof.prove_separatedSlots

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
  exact FeedbackProof.prove_returnExponent

end Feedback
end
