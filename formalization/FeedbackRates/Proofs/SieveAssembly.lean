module

public import FeedbackRates.Proofs.SieveGate

/-!
# Evaluation and height at all places for the expanded polynomial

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

def Pack (s : ℤ[X] → Prop) (p : Piece) :=
  s p.left ∧ s p.right ∧ s p.low ∧ s p.high

def test (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (c : Fin N) (p : Piece) :=
  reading n z (r q.a) c p.left * reading n z (r q.b) c p.right *
  (reading n z (r q.c) c p.low * reading n z (r q.d) c p.high)

def panel (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (c : Fin N) (P : τ → Piece) :=
  ∑ i, test q n z r c (P i)

def sectionValue (q : Shape ι) (P : τ → Piece) (t : ι → ℝ) (l : ι → Fin b) (e : ι → Bool) :=
  ∑ i, value q (P i) (lifted t (place l e))

omit [Fintype ι] in
theorem conjugate_sum (Z : τ → Matrix (Fin N) (Fin N) A) (g : G) :
    conjugate (∑ i, Z i) g = ∑ i, conjugate (Z i) g := by
  ext
  simp only [conjugate,Matrix.map_apply,Matrix.sum_apply,map_sum]

omit [Fintype ι] in
theorem panel_bound (d : 0 < n) (v : N = n*b) (p : 0 < N)
    (a : (z:ℂ) = primitive N) (u : marked b t r) (q : Shape ι) (c : Fin N) (g : G)
    (s : ∀ i, exp |(n:ℝ)*t i| ≤ E)
    (j : ∀ i, Pack (ready b t E L) (P i)) (y : 2 ≤ E) (w : (N:ℝ) ≤ E)
    (size : (Fintype.card τ:ℝ) ≤ E) :
    limitOn (conjugate (panel q n z r c P) g) (E^39) := by
  rw [panel,conjugate_sum]
  refine sum_price (m:=38) size (by linarith) (fun i => ?_)
  obtain ⟨l,r',o,h⟩ := j i
  simp only [test,conjugate,Matrix.map_mul]
  exact mprice y w (mprice y w
    (reading_bound d v p a u _ c g (s _) l y w)
    (reading_bound d v p a u _ c g (s _) r' y w))
    (mprice y w (reading_bound d v p a u _ c g (s _) o y w)
      (reading_bound d v p a u _ c g (s _) h y w))

theorem evaluate_panel (d : 0 < n) (v : N = n*b) (p : 0 < N)
    (a : (z:ℂ) = primitive N) (u : marked b t r)
    (m : Labels N z r g c (move d v l)) (q : Shape ι) (nz : ∀ i, t i ≠ 0)
    (s : ∀ i, good n b (t i) E δ)
    (j : ∀ i, Pack (ready b t E L) (P i))
    (y : 2 ≤ E) (w : (N:ℝ) ≤ E) (r₀ : 0 ≤ ε)
    (size : (Fintype.card τ:ℝ) ≤ E)
    (tail : ∀ z : ℂ, ‖z‖ ≤ radius δ → ‖regular z - partialSum k z‖ ≤ E*ε)
    (e : ι → Bool) :
    acts (digit c) (k+L) (block c (move d v l) δ e) (conjugate (panel q n z r c P) g)
      (sectionValue q P t l e) (E^39*ε) := by
  rw [panel,conjugate_sum]
  refine sum_error (m:=38) size (by linarith) r₀ (fun i => ?_)
  have G (i : ι) {f} (h : ready b t E L f) := gate d v p a u m i (nz i) (s i) h y w r₀ tail
    (S:=block c (move d v l) δ e) (fun _ v => safe v i) (e:=e) (fun _ v => v.2)
  obtain ⟨l,r',o,h⟩ := j i
  simp only [test,conjugate,Matrix.map_mul]
  exact (((G q.a l).mul (G q.b r') y w r₀).mul
    ((G q.c o).mul (G q.d h) y w r₀) y w r₀).error

end Sieve
end Clock

end Kummer
end FeedbackProof
end
