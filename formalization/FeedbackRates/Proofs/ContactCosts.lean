module

public import FeedbackRates.Proofs.ContactDisk

/-!
# Heights and small values of the shifted coefficients

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


def paid (w : ι → Cell) (c : ι → ℝ) (t : Fin 4 → ℝ) (a : ι → ℤ) (M : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ exp M ∧ ∀ i, (a i:ℝ) = c i*(δ*exp (coordinate t (w i)))

omit [Fintype ι] in
theorem include_cost (p : cost B t) (b : ∀ i, box T (w i)) (z : ∀ i, Zval (c i)) :
    ∃ a, paid w c t a (T*B) := by
  obtain ⟨_,_,δ,y,d,v⟩ := p
  have m (i : ι) : Zval (c i*(δ^T * exp (coordinate t (w i)))) :=
    (z i).mul (v (b i))
  unfold Zval at m
  choose a u using m
  refine ⟨a,δ^T,by positivity,?_,fun i => (u i).symm⟩
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ y.le d _

omit [Fintype ι] in
theorem paid.bound (p : paid w c t a M) (h : ∀ i, |c i| ≤ exp H)
    (z : ∀ i, |coordinate t (w i)| ≤ M) (i : ι) :
    |(a i:ℝ)| ≤ exp (H+2*M) := by
  obtain ⟨δ,y,v,x⟩ := p
  rw [x,abs_mul,abs_of_pos (by positivity : 0 < δ*exp _),two_mul,Real.exp_add,Real.exp_add]
  exact mul_le_mul (h i) (mul_le_mul v
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (z i))) (by positivity) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le

def frame (w : ι → Cell) (α : ℝ) (u j : ℕ) (U : ℝ) :=
  ∀ i, ∀ k ≤ j, |along (w i) u| ^ k ≤ exp U ∧ |linear (w i) α u| ^ k ≤ exp U

omit [Fintype ι] in
theorem frame.product (b : frame w α u j U) (h : r ≤ j) (i : ι) :
    |along (w i) u ^ r| * |linear (w i) α u ^ (j-r)| ≤ exp (2*U) := by
  rw [abs_pow,abs_pow,two_mul,Real.exp_add]
  exact mul_le_mul (b i r h).1 (b i (j-r) (by omega)).2 (by positivity) (by positivity)

theorem frame.basic (b : frame w α u j U) (l : r ≤ j)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (v : ∀ i, |(a i:ℝ)| ≤ exp (H+2*M)) :
    |mixed w a u j r α| ≤ exp (2*H+2*U+2*M) := by
  rw [mixed,add_assoc,Real.exp_add]
  apply sum_bound num (by positivity)
  intro i
  rw [abs_mul,abs_mul,mul_assoc]
  apply (mul_le_mul (v i) (b.product l i) (by positivity) (by positivity)).trans_eq
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem paid.decode (p : paid w c t a M) (h : polynomial w a u j = 0) (x : ℝ) :
    ∑ i, shift w c t i * linear (w i) x u ^ j = 0 := by
  obtain ⟨δ,y,_,v⟩ := p
  apply mul_left_cancel₀ y.ne'
  rw [mul_zero]
  have b := eval_real w a u j x
  rw [h,map_zero] at b
  rw [b,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [v,shift]
  ring

end Contact
end LogMatrix.Patch
end FeedbackProof
end
