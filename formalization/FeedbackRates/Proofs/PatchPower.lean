module

public import FeedbackRates.Proofs.PatchDifferentiation

/-!
# Heights of powers of integral linear forms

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

variable {a b : ℕ}

def formPoly (a b j : ℕ) : ℤ[X] := (C (a:ℤ) + C (b:ℤ) * X)^j

theorem formPoly.degree (a b j : ℕ) : (formPoly a b j).natDegree ≤ j := by
  unfold formPoly
  refine natDegree_pow_le.trans (mul_le_of_le_one_right (Nat.zero_le _) ?_)
  exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

theorem formPoly.value (a b j : ℕ) (x : ℝ) :
    aeval x (formPoly a b j) = ((a:ℝ) + b*x)^j := by simp [formPoly]

theorem formPoly.height (a b j : ℕ) : bounded (formPoly a b j) ((a + (b:ℝ))^j) := by
  induction j with
  | zero =>
    intro k
    simp [formPoly,coeff_one]
    split <;> norm_num
  | succ j ih =>
    intro k
    let P := formPoly a b j
    have h : formPoly a b (j+1) = C (a:ℤ) * P + C (b:ℤ) * (X*P) := by
      rw [formPoly,pow_succ',add_mul,mul_assoc]
      rfl
    have v : |((X*P).coeff k:ℝ)| ≤ (a+(b:ℝ))^j := by
      cases k with
      | zero => simp only [coeff_zero_eq_eval_zero,eval_mul,eval_X,zero_mul,Int.cast_zero,
          abs_zero]; positivity
      | succ k => rw [coeff_X_mul]; exact ih k
    rw [h,coeff_add,coeff_C_mul,coeff_C_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,pow_succ',add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih k) (by positivity))
      (mul_le_mul_of_nonneg_left v (by positivity))

theorem formPoly.control (l : (a:ℝ)+b*(1+|α|) ≤ B) (u : B^j ≤ exp U) :
    bounded (formPoly a b j) (exp U) ∧ |aeval α (formPoly a b j)| ≤ exp U := by
  constructor
  · intro k
    apply (formPoly.height a b j k).trans
    exact (pow_le_pow_left₀ (by positivity)
      ((add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg b)
        (le_add_of_nonneg_right (abs_nonneg α)))).trans l) j).trans u
  rw [formPoly.value,abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ j).trans u
  apply (abs_add_le _ _).trans
  rw [abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity))).trans l

end LogMatrix.Patch
end FeedbackProof
end
