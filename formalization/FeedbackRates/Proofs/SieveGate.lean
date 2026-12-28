module

public import FeedbackRates.Proofs.SieveCost

/-!
# A uniform estimate for each input polynomial and each of its shifts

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

def good (n b : ℕ) (x : ℝ) (E δ : ℝ) :=
  exp |(n:ℝ)*x| ≤ E ∧ ‖reg ((n:ℝ)*x)/(n:ℂ)‖ ≤ E^2 ∧
    |(n:ℝ)*x| ≤ δ/2*‖theta‖*((n*b:ℕ):ℝ)

def ready (b : ℕ) (t : ι → ℝ) (E : ℝ) (L : ℕ) (f : ℤ[X]) :=
  f.natDegree ≤ L ∧ (lift f).natDegree ≤ L ∧
  (∀ w : ℂ, ‖w‖ ≤ b → ‖(lift f).eval w‖ ≤ E) ∧
  ∀ (l : ι → Fin b) e i,
    ‖(lift f).eval (lifted t (place l e) i)‖ ≤ E ∧
    ∀ w : ℂ, ‖w‖ ≤ b → ‖(divided (lift f) (lifted t (place l e) i)).eval w‖ ≤ E

omit [Fintype ι] in
theorem reading_bound (d : 0 < n) (v : N = n*b) (p : 0 < N)
    (a : (z:ℂ) = primitive N) (u : marked b t r) (i : ι) (c : Fin N) (g : G)
    (s : exp |(n:ℝ)*t i| ≤ E)
    {f : ℤ[X]} (j : ready b t E L f) (y : 2 ≤ E) (w : (N:ℝ) ≤ E) :
    limitOn (conjugate (reading n z (r i) c f) g) (E^8) := by
  have e : 1 ≤ E := by linarith
  have R := zero_le_one.trans e
  obtain ⟨_,_,l⟩ := labels p a (longer d v u) g
  rw [reading_at]
  have H : limitOn (conjugate (cyclic N z (r i)⁻¹) g) E :=
    fun i' j' => (inverse_bound p a (longer d v u) g i i' j').trans s
  refine mprice (m:=2) (d:=4) y w
    (H.mono (le_self_pow₀ e (by norm_num))) (fun i' j' => ?_)
  rw [response,of_apply,norm_mul]
  refine (mul_le_mul (j.2.2.1 _ (arguments d v c i' j')) ((l.bound p (longer d v u) i i' j').trans s)
    (norm_nonneg _) R).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ e (by norm_num)

omit [Fintype ι] in
theorem gate (d : 0 < n) (v : N = n*b) (p : 0 < N)
    (a : (z:ℂ) = primitive N) (u : marked b t r)
    (m : Labels N z r g c (move d v l)) (i : ι) (nz : t i ≠ 0)
    (s : good n b (t i) E δ) {f : ℤ[X]} (j : ready b t E L f)
    (y : 2 ≤ E) (w : (N:ℝ) ≤ E) (r₀ : 0 ≤ ε)
    (tail : ∀ z : ℂ, ‖z‖ ≤ radius δ → ‖regular z - partialSum k z‖ ≤ E*ε)
    (safeCols : ∀ j ∈ S, c*j + move d v l i ∉ boundary N δ)
    (bits : ∀ j ∈ S, wrap c (move d v l) j = e) :
    Report c (k+L) S E ε (conjugate (reading n z (r i) c f) g)
      ((lift f).eval (lifted t (place l e) i)) 8 := by
  have A : 1 ≤ E := by linarith
  have B := zero_le_one.trans A
  have J := j.2.2.2 l e i
  refine ⟨reading_bound d v p a u i c g s.1 j y w,
    J.1.trans (le_self_pow₀ A (by norm_num)),?_⟩
  have T := interpolate (M:=conjugate (cyclic N z (r i)) g) (lift f) (lifted t (place l e) i)
    (scale n t i) d p (v.symm ▸ s.2.2) (mul_ne_zero (Nat.cast_ne_zero.mpr d.ne') nz) tail
    (fun i' j' => J.2 _ (arguments d v c i' j'))
    (l:=fun j => c*j + move d v l i) safeCols (fun j h => placed d v c j l (bits _ h) i)
    (by rw [m.transport p (longer d v u) i]; intros; rfl)
  have m' : limitOn (conjugate (cyclic N z (r i)⁻¹) g) E :=
    fun i' j' => (inverse_bound p a (longer d v u) g i i' j').trans s.1
  refine (evaluate a p (u i).1.1 m' T).mono (Nat.add_le_add_left j.2.1 _) ?_
  calc
    _ ≤ E*(E*(E^2*E*(E*ε))) := by gcongr; exact s.2.1
    _ = E^6*ε := by ring
    _ ≤ E^8*ε := by gcongr; norm_num

end Sieve
end Clock

end Kummer
end FeedbackProof
end
