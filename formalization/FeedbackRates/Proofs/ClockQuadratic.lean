module

public import FeedbackRates.Proofs.ClockAction

/-!
# Expressing a quadratic relation between logarithms by the ranks of algebraic matrices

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h : ι → Fin n}

theorem limitOn.mono (a : limitOn M B) (e : B ≤ Y) : limitOn M Y :=
  fun i j => (a i j).trans e

def test (q : Shape ι) (A : ι → Matrix (Fin n) (Fin n) Kummer.A) :=
  A q.a * A q.b - A q.c * A q.d

theorem evaluate (q : Shape ι) (A : ι → Matrix (Fin n) (Fin n) Kummer.A)
    (f : ι → Fin n → ℂ) (g : G)
    (p : ∀ i, small (conjugate (A i) g - diagonal (f i)) k B)
    (a : ∀ i, limitOn (conjugate (A i) g) Y) (b : ∀ i, limitOn (diagonal (f i)) Y)
    (e : 0 ≤ Y) :
    small (conjugate (test q A) g - diagonal (fun j => q.quad (fun i => f i j)))
      (4*k) (4*(n*(Y*B))) := by
  have w := products (p q.a) (p q.b) (b q.a) (a q.b) e
  have l := products (p q.c) (p q.d) (b q.c) (a q.d) e
  have d := w.sub l
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
    sub_sub_sub_comm,Matrix.diagonal_sub,
    show k+k+(k+k) = 4*k by omega,← add_mul,show (2:ℝ)+2=4 by norm_num] at d
  simp only [conjugate,test,Matrix.map_sub _ (map_sub (included g)),Matrix.map_mul]
  exact d

def probe (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (c : Fin n) (h : ι → Fin n) :=
  test q (fun i => increment n z (r i) c (h i))

theorem reading (q : Shape ι) (a : (z:ℂ) = primitive n) (l : Labels n z r g c h)
    (p : 0 < n) (u : marked n t r) (v : ∀ i, small (clock n (t i)) k B)
    (b : 0 ≤ B) (d : 0 ≤ Y)
    (e : ∀ i, exp |t i| ≤ Y) (f : ∀ i, ceiling n (t i) ≤ Y)
    (w : ∀ i, ‖normalized t i‖ ≤ Y) :
    small (conjugate (probe q n z r c h) g - scalarMatrix n (q.quad (normalized t)))
      (4*k) (4*(n*(Y*(n*(Y*B))))) := by
  exact evaluate q (fun i => increment n z (r i) c (h i)) (fun i _ => normalized t i) g
    (fun i => (increment_small a l p u i (v i)).mono le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e i) b) (Nat.cast_nonneg _)))
    (fun i => (increment_limit a l p u i _).mono (f i)) (fun i => limitOn.diag fun _ => w i) d

end Clock

end Kummer
end FeedbackProof
end
