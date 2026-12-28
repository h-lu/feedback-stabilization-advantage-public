module

public import FeedbackRates.Proofs.HermiteTaylor

/-!
# Accuracy of the mixed derivatives at finite order

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}


open Kummer.Estimate (trunc trunc_tail)

theorem cut_error (w : 0 ≤ σ) (h : |y| ≤ exp B) (u : |x|+i ≤ exp B)
    (g : 0 ≤ B) (p : K+i+j ≤ n) :
    |entry x y i j - cut n x y i j| ≤
      exp ((i+j:ℝ)*B + exp σ*|x*y| - σ*K) := by
  induction j generalizing i n with
  | zero =>
    have v : n = n-i+i := (Nat.sub_add_cancel (by omega)).symm
    rw [start,v,cut_start,← mul_sub,abs_mul,abs_pow,Nat.cast_zero,add_zero,add_sub_assoc,
      Real.exp_add,Real.exp_nat_mul]
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) _ (abs_nonneg _) (by positivity)
    exact (trunc_tail w _ _).trans (Real.exp_le_exp.mpr (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) w) _))
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [succ,cut_next,add_sub_add_comm,← mul_sub,← mul_sub]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,Nat.abs_cast]
      have a := (Nat.cast_le (α:=ℝ)).mpr (Nat.sub_le i 1)
      let S := exp ((i+j:ℝ)*B + exp σ*|x*y| - σ*K)
      have v : |entry x y (i-1) j - cut n x y (i-1) j| ≤ S := by
        apply (ih (i:=i-1) (by linarith) (by omega)).trans
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right a g])
      apply (add_le_add (mul_le_mul_of_nonneg_left (ih u (by omega)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _))).trans
      change |x| * S + i * S ≤ _
      rw [← add_mul]
      apply (mul_le_mul_of_nonneg_right u (show 0 ≤ S by unfold S; positivity)).trans
      unfold S
      rw [← Real.exp_add,Nat.cast_succ]
      exact (congrArg exp (by ring)).le

variable [Fintype ι] [Fintype κ] {u : ι → ℝ} {v : κ → ℝ}

omit [Fintype ι] [Fintype κ] in
theorem error_bound (w : 0 ≤ σ) (h : ∀ j, |v j| ≤ exp B)
    (a : ∀ i, |u i|+J ≤ exp B) (g : 0 ≤ B) (d : K+2*J ≤ n)
    (z : ∀ i j, |u i*v j| ≤ H) (p : ι × Fin J) (q : κ × Fin J) :
    ‖table u v J p q - approx n u v J p q‖ ≤
      exp (2*J*B+exp σ*H-σ*K) := by
  rw [table,approx,of_apply,of_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have i := p.2.isLt
  have j := q.2.isLt
  have b : (p.2.val:ℝ) ≤ J := Nat.cast_le.mpr i.le
  have c : (q.2.val:ℝ) ≤ J := Nat.cast_le.mpr j.le
  refine (cut_error (K:=K) w (h _) ((add_le_add le_rfl b).trans (a _)) g (by omega)).trans ?_
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right (show (p.2.val:ℝ)+q.2.val ≤ 2*J by linarith) g,
    mul_le_mul_of_nonneg_left (z p.1 q.1) (Real.exp_pos σ).le]
end Hermite
end LogMatrix
end FeedbackProof
end
