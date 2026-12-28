module

public import FeedbackRates.Proofs.PatchPolynomial

/-!
# From vanishing weighted moments to exact identities at a rational point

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

open Polynomial
variable {p : ι → ℤ[X]} {α M σ D : ℝ} {j : ℕ}

open Kummer.Estimate

theorem short_sum (h : ∀ r < K, ∑ i, c i * coordinate t (w i) ^ r = 0)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (l : ∀ i, |c i| ≤ exp H * exp U)
    (a : ∀ i, |coordinate t (w i)| ≤ B) (s : 0 ≤ σ) :
    |atExp w c t| ≤ exp (2*H + U + exp σ * B - σ*K) := by
  have b : ∑ i, c i * trunc K (coordinate t (w i)) = 0 := by
    simp only [trunc,Finset.mul_sum,mul_div_assoc']
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    rw [← Finset.sum_div,h j (Finset.mem_range.mp hj),zero_div]
  rw [atExp,← sub_zero (∑ _, _),← b,← Finset.sum_sub_distrib,
    add_sub_assoc,add_assoc,Real.exp_add,Real.exp_add]
  refine sum_bound num (by positivity) fun i => ?_
  rw [← mul_sub,abs_mul,← mul_assoc]
  exact mul_le_mul (l i) ((trunc_tail s _ _).trans
    (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left (a i) (Real.exp_pos _).le)
      le_rfl))) (abs_nonneg _) (by positivity)

def weighted (w : ι → Cell) (c : ι → ℝ) (t : Fin 4 → ℝ) (p : ι → ℤ[X]) (x : ℝ) :=
  atExp w (fun i => c i * aeval x (p i)) t

theorem cost.coefficients (f : cost B t) (b : ∀ i, box T (w i)) (z : ∀ i, Zval (c i))
    (l : ∀ i, |c i| ≤ exp H) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ exp (T*B) ∧
    ∃ a : ι → ℤ, (∀ i, |(a i:ℝ)| ≤ exp (H+2*(T*B))) ∧
      ∀ p : ι → ℤ[X], ∀ x : ℝ, aeval x (action p a) = δ * weighted w c t p x := by
  obtain ⟨δ,d,v,y⟩ := f.2.2
  have r (i : ι) : Zval (c i * (δ^T * exp (coordinate t (w i)))) :=
    (z i).mul (y (b i))
  unfold Zval at r
  choose a k using r
  have u : δ^T ≤ exp (T*B) := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ d.le v _
  refine ⟨δ^T,by positivity,u,a,fun i => ?_,fun p x => ?_⟩
  · rw [← k,abs_mul,abs_of_pos (by positivity : 0 < δ^T * exp _),Real.exp_add,
      two_mul,Real.exp_add]
    exact mul_le_mul (l i) (mul_le_mul u
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (f.size (b i)))) (by positivity)
      (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
  rw [action.read,weighted,atExp,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← k]; ring

end LogMatrix.Patch
end FeedbackProof
end
