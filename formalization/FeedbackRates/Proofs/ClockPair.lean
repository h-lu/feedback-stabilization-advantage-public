module

public import FeedbackRates.Proofs.ClockRecovery

/-!
# Removing the radical labels by conjugating a second copy at the chosen place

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

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

variable {f τ : G} {Z W : Matrix (Fin n) (Fin n) A}

def reflected (M : Matrix (Fin n) (Fin n) ℂ) := M.map (conj : ℂ → ℂ)

theorem reflected_sub (M N : Matrix (Fin n) (Fin n) ℂ) :
    reflected (M-N) = reflected M - reflected N := by
  ext; simp [reflected]

theorem reflected_diag (v : Fin n → ℂ) :
    reflected (diagonal v) = diagonal (fun i => conj (v i)) := by
  exact Matrix.diagonal_map (map_zero (conj : ℂ →+* ℂ))

open scoped ComplexOrder in
theorem small.reflect (p : small M k B) : small (reflected M) k B := by
  obtain ⟨X,d,a⟩ := p
  have e : reflected X = X.transpose.conjTranspose := rfl
  refine ⟨reflected X,?_,fun i j => ?_⟩
  · rwa [e,rank_conjTranspose,rank_transpose]
  rw [reflected,reflected,map_apply,map_apply,← map_sub,Complex.norm_conj]
  exact a i j

theorem limitOn.reflect (p : limitOn M B) : limitOn (reflected M) B :=
  fun i j => by rw [reflected,map_apply,Complex.norm_conj]; exact p i j

def twisted (Z : Matrix (Fin n) (Fin n) A) (g f : G) :=
  Z.map g - Z.map (starAlg*f)

theorem twisted_at (Z : Matrix (Fin n) (Fin n) A) (g f : G) :
    conjugate (twisted Z g f) 1 = conjugate Z g - reflected (conjugate Z f) := by
  ext i j
  simp only [conjugate,twisted,reflected,Matrix.map_apply,Matrix.sub_apply,map_sub,
    inc_apply,AlgEquiv.one_apply,AlgEquiv.mul_apply,star_coe]

def pair (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (c : Fin n) (g f : G) :=
  test q (fun i => twisted (action n z (r i) c) g f)

/-- Only the cyclotomic orientation is used as a label in this test. -/
def observed (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (c : Fin n) (g f : G) :=
  conjugate (pair q n z r c g f) 1

def twice (t : ι → ℝ) : ι → ℝ := fun i => 2 * t i

theorem pair_digit (c : Fin n) (h h' : ι → Fin n) (t : ι → ℝ) (i : ι) (j : Fin n) :
    translated c (h i) (t i) j - conj (translated c (h' i) (t i) j) =
      offset c h' h (twice t) i j := by
  have x : conj theta = -theta := by simp [theta, Complex.conj_ofNat]
  rw [offset,translated,translated,translated,map_add,map_div₀,x,
    Complex.conj_natCast,Complex.conj_ofReal,twice,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem twisted_small (a : (z:ℂ) = primitive n) (l : Labels n z r g c h)
    (l' : Labels n z r f c h') (p : 0 < n) (u : marked n t r) (i : ι)
    (b : small (clock n (t i)) k B) :
    small (conjugate (twisted (action n z (r i) c) g f) 1 -
      diagonal (offset c h' h (twice t) i)) (k+k) (2*(n*(exp |t i| * B))) := by
  have x := (action_small a l p u i b).sub (action_small a l' p u i b).reflect
  rw [reflected_sub,reflected_diag,sub_sub_sub_comm,Matrix.diagonal_sub] at x
  simp only [pair_digit c h h' t i] at x
  rwa [twisted_at,two_mul]

end Clock

end Kummer
end FeedbackProof
end
