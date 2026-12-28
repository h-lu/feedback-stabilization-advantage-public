module

public import FeedbackRates.Proofs.ClusterLower

/-!
# Using coefficient bounds instead of estimates on a disk

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

theorem powers (a : ‖w‖ ≤ exp A) (b : ‖z‖ ≤ exp A) (d : 0 ≤ A) (n : ℕ) :
    ‖w^n-z^n‖ ≤ exp (n*(A+1)) * ‖w-z‖ := by
  induction n with
  | zero => simp [norm_nonneg]
  | succ n ih =>
    have u := (norm_add_le (w*(w^n-z^n)) (z^n*(w-z)))
    rw [norm_mul,norm_mul,norm_pow] at u
    have m : ‖z‖^n ≤ exp (n*(A+1)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (b.trans (Real.exp_le_exp.mpr (by linarith))) _
    have g := u.trans (add_le_add (mul_le_mul a ih (norm_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right m (norm_nonneg _)))
    rw [show w*(w^n-z^n)+z^n*(w-z) = w^n.succ-z^n.succ by simp only [pow_succ]; ring] at g
    apply g.trans
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,Real.exp_add A]
    have e : exp A + 1 ≤ exp A * exp 1 := by
      have := Real.add_one_le_exp 1
      nlinarith [Real.one_le_exp_iff.mpr d]
    linarith only [mul_le_mul_of_nonneg_right e
      (mul_nonneg (Real.exp_pos (n*(A+1))).le (norm_nonneg (w-z)))]

theorem coef (a : bounded p (exp H)) (n : ℕ) :
    ‖(overC p).coeff n‖ ≤ exp H := by
  rw [overC,coeff_map,algebraMap_int_eq,eq_intCast,Complex.norm_intCast]
  exact a n

def charge (x H : ℝ) (D : ℕ) := H + D*(3+|x|)

theorem entry (a : bounded p (exp H)) (b : p.natDegree ≤ D) (u : ‖w‖ ≤ 1) (x : ℝ) :
    ‖(overC p).eval w‖ ≤ exp (charge x H D) := by
  rw [eval_eq_sum_range,degree_over]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (exp H) (fun i _ => ?_)).trans ?_)
  · rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) u)).trans (coef a i)
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm,charge,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr
    ((Nat.cast_le.mpr b).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [abs_nonneg x]))))

theorem change_bound (a : bounded p (exp H)) (b : p.natDegree ≤ D)
    (u : ‖w-x‖ ≤ 1) :
    ‖(overC p).eval w - (overC p).eval (x:ℂ)‖ ≤ exp (charge x H D)*‖w-x‖ := by
  have e : ‖(x:ℂ)‖ ≤ exp |x| := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |x|]
  have f : ‖w‖ ≤ exp |x| :=
    (show ‖w‖ ≤ ‖w-x‖+‖(x:ℂ)‖ by simpa using norm_add_le (w-x) (x:ℂ)).trans
      (by simp only [Complex.norm_real,Real.norm_eq_abs]; linarith [Real.add_one_le_exp |x|])
  rw [eval_eq_sum_range,eval_eq_sum_range,degree_over,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (exp H * (exp (D*(|x|+1))*‖w-x‖)) (fun i h => ?_)).trans ?_)
  · rw [← mul_sub,norm_mul]
    have hi := (Nat.le_of_lt_succ (Finset.mem_range.mp h)).trans b
    exact mul_le_mul (coef a _) ((powers f e (abs_nonneg x) i).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)))
        (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc (exp H),← mul_assoc,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp,charge]
  linarith only [(Nat.cast_le (α:=ℝ)).mpr b,Nat.cast_nonneg (α:=ℝ) D]

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
