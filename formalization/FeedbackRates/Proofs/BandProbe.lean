module

public import FeedbackRates.Proofs.BandPacket

/-!
# Linear matrix tests for a diagonal operator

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

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] [Fintype κ] {Z : Matrix ι κ A} {M P E : Matrix ι κ ℂ}

variable [Fintype X] [DecidableEq X]

def acts (L : Matrix ι X ℂ) (R : Matrix X κ ℂ) (f : X → ℂ) :=
  L * diagonal f * R

def nonexpanding (R : Matrix X κ ℂ) := ∀ x : X → ℂ, energy (x ᵥ* R) ≤ energy x

omit [Fintype ι] in
theorem diagonal_rows {L : Matrix ι X ℂ} (h : rows L C)
    {f : X → ℂ} (a : ∀ x, ‖f x‖ ≤ exp B) : rows (L * diagonal f) (C+B) := by
  intro i
  rw [show 2*(C+B) = 2*C+(B+B) by ring, Real.exp_add,Real.exp_add B,← sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (sq_nonneg _))
  unfold energy
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [Matrix.row,Matrix.mul_diagonal,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (a x) 2) (sq_nonneg _)

omit [Fintype ι] in
theorem passed {L : Matrix ι X ℂ} {R : Matrix X κ ℂ} (h : rows L C) (u : nonexpanding R)
    {f : X → ℂ} (a : ∀ x, ‖f x‖ ≤ exp B) : rows (acts L R f) (C+B) := by
  intro i
  exact (u ((L*diagonal f).row i)).trans (diagonal_rows h a i)

omit [Fintype ι] in
theorem rows.add (p : rows P B) (q : rows E B) : rows (P+E) (B+1) := by
  intro i
  have w : energy ((P+E).row i) ≤ 2 * energy (P.row i) + 2 * energy (E.row i) := by
    simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,Matrix.row,Matrix.add_apply]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg (‖P i j‖ - ‖E i j‖),
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (P i j) (E i j)) 2]
  have a := p i
  have b := q i
  rw [show 2*(B+1) = 2*B+(1+1) by ring,Real.exp_add,Real.exp_add 1]
  have z : 4 ≤ exp 1*exp 1 := by nlinarith [Real.add_one_le_exp 1]
  linarith only [w,a,b,mul_le_mul_of_nonneg_left z (Real.exp_pos (2*B)).le]

structure Probe (X ι κ : Type) where
  base : Matrix ι κ A
  left : Matrix ι X A
  right : Matrix X κ A

namespace Probe

def apply (P : Probe X ι κ) (f : X → A) := P.base + P.left * diagonal f * P.right

def view (P : Probe X ι κ) (g : G) (f : X → ℂ) :=
  conjugate P.base g + acts (conjugate P.left g) (conjugate P.right g) f

omit [Fintype ι] [Fintype κ] in
theorem read (P : Probe X ι κ) (f : X → A) (g : G) :
    conjugate (P.apply f) g = P.view g (fun x => included g (f x)) := by
  simp only [apply,view,acts,conjugate,Matrix.map_add _ (map_add _),Matrix.map_mul,
    Matrix.diagonal_map (map_zero _)]
end Probe

end Band

end Kummer
end FeedbackProof
end
