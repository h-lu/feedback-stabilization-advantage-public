module

public import FeedbackRates.Proofs.SieveAssembly

/-!
# An approximation to a diagonal matrix on a single cycle

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}
variable {E : ℝ} {e : ι → Bool} {Z : Matrix (Fin N) (Fin N) A}

def outcome (q : Shape ι) (P : τ → Piece) (t : ι → ℝ) (J : Set (ι → Fin b)) :=
  ∀ l : ι → Fin b, ∀ e, sectionValue q P t l e = 0 ↔ l ∈ J

def clearAt (q : Shape ι) (P : τ → Piece) (t : ι → ℝ) (J : Set (ι → Fin b)) (N : ℕ) (B : ℝ) :=
  ∀ l : ι → Fin b, l ∉ J → ∀ e, (N:ℝ)*(B+B) < ‖sectionValue q P t l e‖

def pattern (M : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) (B : ℝ) (p : Prop) :=
  (p → small M m B) ∧ (¬p → ∀ k, small M k B → N ≤ k + m)

theorem diagonalize {α : (ι → Bool) → ℂ}
    (p : Labels N z r g c h)
    (y : 0 ≤ ε) (v : ∀ e, acts (digit c) L (block c h δ e) M (α e) ε) :
    small (M - diagonal (fun j => α (wrap c h j)))
      (pieces ι * (L+1) + Fintype.card ι * (2*⌈δ*N⌉₊)) (pieces ι * ε) := by
  classical
  have a : Fintype.card (ι → Bool) = pieces ι := by simp [pieces]
  have G : ∀ e, compress (digit c) L (block c h δ e)
      (M - diagonal (fun j => α (wrap c h j))) ε := by
    intro e i
    obtain ⟨P,d,w⟩ := v e i
    refine ⟨P,d,fun j f => ?_⟩
    have m : (diagonal (fun j => α (wrap c h j))) i j =
        (α e • (1 : Matrix (Fin N) (Fin N) ℂ)) i j := by
      by_cases k : i = j
      · subst i
        simp [f.2]
      simp [k]
    rw [Matrix.sub_apply,m]
    exact w _ f
  have b := collect (discarded c h δ) (wrap c h) y G
  rw [a] at b
  exact b.mono (Nat.add_le_add_left (discarded_count p δ) _) le_rfl

omit [Fintype ι] in
theorem separate (o : outcome q P t J) (v : clearAt q P t J N B)
    (l : ι → Fin b) (f : Fin N → (ι → Bool)) (h : 0 ≤ B)
    (r : small (M - diagonal (fun j => sectionValue q P t l (f j))) L B) :
    pattern M L B (l ∈ J) := by
  refine ⟨fun i => ?_,fun i _ p => split_lower h h r p fun _ => v l i _⟩
  simpa only [fun e => (o l e).mpr i,Matrix.diagonal_zero,sub_zero] using r

theorem panel_pattern (d : 0 < n) (v : N = n*b) (p : 0 < N)
    (a : (z:ℂ) = primitive N) (u : marked b t r)
    (m : Labels N z r g c (move d v l)) (nz : ∀ i, t i ≠ 0)
    (s : ∀ i, good n b (t i) E δ)
    (j : ∀ i, Pack (ready b t E L) (P i))
    (y : 2 ≤ E) (w : (N:ℝ) ≤ E) (r₀ : 0 ≤ ε)
    (size : (Fintype.card τ:ℝ) ≤ E)
    (tail : ∀ z : ℂ, ‖z‖ ≤ radius δ → ‖regular z - partialSum k z‖ ≤ E*ε)
    (o : outcome q P t J) (f : clearAt q P t J N B)
    (price : pieces ι * (E^39*ε) ≤ B)
    (count : pieces ι * (k+L+1) + Fintype.card ι * (2*⌈δ*N⌉₊) ≤ D) :
    pattern (conjugate (panel q n z r c P) g) D B (l ∈ J) := by
  have a₀ : 0 ≤ E := by linarith
  apply separate o f l (wrap c (move d v l)) (le_trans (by positivity) price)
  exact (diagonalize m (by positivity : 0 ≤ E^39*ε)
    (evaluate_panel d v p a u m q nz s j y w r₀ size tail)).mono count price

end Sieve
end Clock

end Kummer
end FeedbackProof
end
