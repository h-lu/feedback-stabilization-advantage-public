module

public import FeedbackRates.Proofs.ClockErrors

/-!
# The conjugated integer label and its scalar increment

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

def action (n : ℕ) (z w : A) (c : Fin n) :=
  cyclic n z w⁻¹ * diagonal (fun j => ((c*j).val:A)) * cyclic n z w

def increment (n : ℕ) (z w : A) (c h : Fin n) :=
  action n z w c - diagonal (fun j => ((c*j+h).val:A))

theorem action_at (z w : A) (g : G) (c : Fin n) :
    conjugate (action n z w c) g = conjugate (cyclic n z w⁻¹) g *
      diagonal (digit c) * conjugate (cyclic n z w) g := by
  simp only [conjugate,action,Matrix.map_mul,Matrix.diagonal_map (map_zero (included g)),
    map_natCast]
  rfl

theorem action_small (a : (z:ℂ) = primitive n) (l : Labels n z r g c h)
    (p : 0 < n) (u : marked n t r) (i : ι) (b : small (clock n (t i)) k Y) :
    small (conjugate (action n z (r i) c) g - diagonal (translated c (h i) (t i)))
      k (n*(exp |t i| * Y)) := by
  have w := l.lift p u i b
  rw [difference_eq] at w
  have f := (w.mul_left (N:=conjugate (cyclic n z (r i)⁻¹) g)
    (Y:=exp |t i|) (inverse_bound p a u g i) (Real.exp_pos _).le).neg
  rw [mul_sub,← Matrix.mul_assoc,invert_at a p (u i).1.1,Matrix.one_mul,
    ← Matrix.mul_assoc,neg_sub,← action_at] at f
  exact f

theorem digit_limit (c : Fin n) : limitOn (diagonal (digit c)) n := by
  refine limitOn.diag fun i => ?_
  rw [digit,Complex.norm_natCast]
  exact_mod_cast (c*i).isLt.le

theorem translate_limit (c h : Fin n) : limitOn (diagonal (fun j => ((c*j+h).val:ℂ))) n := by
  refine limitOn.diag fun i => ?_
  rw [Complex.norm_natCast]
  exact_mod_cast (c*i+h).isLt.le

def ceiling (n : ℕ) (x : ℝ) : ℝ := n*((n*(exp |x| * n))*exp |x|)+n

theorem increment_at (z w : A) (g : G) (c h : Fin n) :
    conjugate (increment n z w c h) g =
      conjugate (action n z w c) g - diagonal (fun j => ((c*j+h).val:ℂ)) := by
  simp only [increment,conjugate,Matrix.map_sub _ (map_sub (included g)),
    Matrix.diagonal_map (map_zero (included g)),map_natCast]

theorem increment_limit (a : (z:ℂ) = primitive n) (l : Labels n z r g c h)
    (p : 0 < n) (u : marked n t r) (i : ι) (h' : Fin n) :
    limitOn (conjugate (increment n z (r i) c h') g) (ceiling n (t i)) := by
  rw [increment_at,action_at]
  have w : limitOn (conjugate (cyclic n z (r i)⁻¹) g) (exp |t i|) := inverse_bound p a u g i
  exact ((w.mul (digit_limit c) (Real.exp_pos _).le).mul (l.bound p u i)
    (by positivity)).sub (translate_limit c h')

def scalarMatrix (n : ℕ) (v : ℂ) := diagonal (fun _ : Fin n => v)

theorem increment_small (a : (z:ℂ) = primitive n) (l : Labels n z r g c h)
    (p : 0 < n) (u : marked n t r) (i : ι) (b : small (clock n (t i)) k Y) :
    small (conjugate (increment n z (r i) c (h i)) g - scalarMatrix n (normalized t i))
      k (n*(exp |t i| * Y)) := by
  rw [increment_at,sub_sub,scalarMatrix,Matrix.diagonal_add]
  exact action_small a l p u i b

end Clock

end Kummer
end FeedbackProof
end
