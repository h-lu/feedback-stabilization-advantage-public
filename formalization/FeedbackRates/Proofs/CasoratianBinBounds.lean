module

public import FeedbackRates.Proofs.CasoratianDivisors

/-!
# Weighted Pascal recurrence for the sizes of shifted binomial coefficients

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {D A l i j : ℕ} {R S : ℝ} {f g : ℂ[X]}

theorem bin_coeff (j k : ℕ) : ‖(bin j).coeff k‖ ≤ exp j := by
  induction j generalizing k with
  | zero =>
    by_cases h : k = 0
    · simp [h,bin]
    simp [bin,coeff_one,h]
  | succ j ih =>
    have t : ‖(X * bin j).coeff k‖ ≤ exp j := by
      cases k with
      | zero => simpa using (Real.exp_pos j).le
      | succ k => rw [coeff_X_mul]; exact ih k
    have u := congrArg (fun p : ℂ[X] => ‖p.coeff k‖) (bin_step j)
    simp only [coeff_C_mul,coeff_sub,norm_mul,Complex.norm_natCast] at u
    refine le_trans ?_ (Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_succ j)))
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (j+1:ℕ))
    rw [u]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (Nat.cast_nonneg _)) t

theorem bin_shift (s : 0 ≤ S) (j m k : ℕ) :
    ‖(taylor (m:ℂ) (bin j)).coeff k‖ ≤ exp ((1+S)*j + exp (-S)*m) := by
  induction m generalizing j with
  | zero =>
    rw [Nat.cast_zero,Nat.cast_zero,taylor_zero]
    exact (bin_coeff j k).trans (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) j]))
  | succ m ih =>
    cases j with
    | zero =>
      rw [bin,taylor_one,map_one,Nat.cast_zero,mul_zero,zero_add]
      refine le_trans ?_ (Real.one_le_exp (by positivity))
      by_cases h : k = 0
      · simp [h]
      simp [h,coeff_one]
    | succ j =>
      rw [Nat.cast_succ,← taylor_taylor,pascal,map_add,coeff_add]
      apply (norm_add_le _ _).trans
      refine (add_le_add (ih (j+1)) (ih j)).trans ?_
      let T := (1+S)*((j+1:ℕ):ℝ) + exp (-S)*m
      calc
        _ ≤ exp T + exp T * exp (-S) := by
          refine add_le_add le_rfl ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          unfold T
          push_cast
          linarith
        _ = exp T * (exp (-S)+1) := by ring
        _ ≤ exp T * exp (exp (-S)) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add,Nat.cast_succ m]; unfold T; congr 1; ring


def small (J : ℕ) (H : ℝ) (f : ℂ[X]) := ∀ k < J, ‖f.coeff k‖ ≤ exp H

theorem convolution {a : ℕ × ℕ → ℂ} (h : k < J)
    (u : ∀ i j, i + j = k → ‖a (i,j)‖ ≤ exp H) :
    ‖∑ t ∈ Finset.antidiagonal k, a t‖ ≤ exp (H+J) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => exp H)
    fun ⟨i,j⟩ e => u i j (Finset.mem_antidiagonal.mp e)).trans ?_)
  rw [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr h).trans
    (by linarith [Real.add_one_le_exp J])) (Real.exp_pos _).le

theorem small.mul (u : small J H f) (v : small J Y g) :
    small J (H+Y+J) (f*g) := by
  intro k h
  rw [coeff_mul]
  apply convolution h
  intro i j w
  rw [norm_mul,Real.exp_add]
  exact mul_le_mul (u i (by omega)) (v j (by omega)) (norm_nonneg _) (Real.exp_pos _).le

theorem small.pow (u : small J H f) (b : ℕ) : small J (b*(H+J)) (f^b) := by
  induction b with
  | zero =>
    intro k _
    by_cases h : k = 0
    · simp [h]
    simp [h,coeff_one]
  | succ b h =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact h.mul u

theorem balanced_bound (s : 0 ≤ S) (a : 0 < J) (l m : ℕ) :
    small J ((1+S)*l + J*(exp (-S)*m + J) + J) (taylor (m:ℂ) (balanced J l)) := by
  have u (j : ℕ) : small J ((1+S)*j+exp (-S)*m) (taylor (m:ℂ) (bin j)) :=
    fun k _ => bin_shift s _ _ k
  rw [balanced,taylor_mul,taylor_pow,taylor_pow]
  convert ((u (l/J)).pow (J-l%J)).mul ((u (l/J+1)).pow (l%J)) using 1
  rw [Nat.cast_sub (Nat.mod_lt l a).le,Nat.cast_succ]
  have t := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod l J)
  rw [Nat.cast_add,Nat.cast_mul] at t
  linear_combination -(1+S) * t

end LogMatrix.Casoratian
end FeedbackProof
end
