module

public import FeedbackRates.Proofs.SixGapSampling

/-!
# Transferring vanishing across perturbed exponentials

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}


theorem bounded (i : Index D) (n : Fin 2) : index i n ≤ D := (i n).isLt.le

theorem freq (α : ℝ) (i : Index D) : frequency α i = slope α (index i) := by
  rw [freq_index]
  rfl

theorem height_freq (α : ℝ) (i : Index D) :
    |frequency α i| ≤ (D:ℝ)*(1+|α|) := by
  rw [freq_index,mul_add,mul_one,mul_comm (D:ℝ)]
  have h (j) : ((i j).val:ℝ) ≤ D := Nat.cast_le.mpr (i j).isLt.le
  apply (abs_add_le _ _).trans
  rw [abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))

theorem expression (c : Index D → ℝ) (x y : ℝ) :
    aeval (point x y) (poly c) = ∑ a, c a * exp (read (index a) x y) := by
  rw [poly,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [aeval_monomial,value]
  rfl

variable {δ : ι → ℝ} {c : Index D → ℝ}
variable (S : Samples s t D δ α H)
include S


theorem near_pair (a : Power) (ha : ∀ i, a i ≤ D) (i j : ι) :
    |read a (s i+s j) (t i+t j) - slope α a * (s i+s j)| ≤ exp (-(28*H)) := by
  rw [read_sum, mul_add, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (residual S i (ha 1))
    (residual S j (ha 1))).trans ?_)
  rw [← two_mul,show -(28*H) = H + -(29*H) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [S.good,Real.add_one_le_exp H]) (Real.exp_pos _).le

theorem exponential (a : Index D) (i j : ι) :
    |exp (read (index a) (s i+s j) (t i+t j)) - exp (frequency α a * (s i+s j))| ≤
        exp (-(26*H)) := by
  have e := near_pair S (index a) (bounded a) i j
  rw [← freq] at e
  have l : read (index a) (s i+s j) (t i+t j) ≤ 2*H := by
    rw [read_sum]
    linarith [S.upper i _ (bounded a),S.upper j _ (bounded a)]
  have k : frequency α a * (s i+s j) ≤ 2*H := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    have g : |frequency α a| ≤ exp 1 * ((D:ℝ)*(1+|α|)) :=
      (height_freq α a).trans (le_mul_of_one_le_left (by positivity)
        (Real.one_le_exp_iff.mpr zero_le_one))
    exact (mul_le_mul_of_nonneg_right g (abs_nonneg _)).trans
      ((S.range i j).trans (by linarith [S.good]))
  refine (absolute l k).trans ((mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem small_error (sc : ∀ a, |c a| ≤ exp H) (i j : ι) :
    |aeval (point (s i+s j) (t i+t j)) (poly c) -
      jet Finset.univ (frequency α) c 0 (s i+s j)| ≤ exp (-(24*H)) := by
  simp only [expression,jet,pow_zero,mul_one,← Finset.sum_sub_distrib]
  rw [show -(24*H) = 2*H + -(26*H) by ring,Real.exp_add]
  apply sum_bound (by rw [card_index,Nat.cast_pow]; exact S.count) (by positivity)
  intro a
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (sc _) (exponential S a i j) (abs_nonneg _) (Real.exp_pos _).le

theorem clear_sum (z : ∀ i, Zval (c i)) (i j : ι) :
    Zval (δ i*δ j * aeval (point (s i+s j) (t i+t j)) (poly c)) := by
  rw [expression,Finset.mul_sum]
  apply Zval.sum
  intro a
  rw [read_sum,Real.exp_add]
  convert (z a).mul ((S.clear i _ (bounded a)).mul (S.clear j _ (bounded a))) using 1
  ring

end Torus.SixGap
end FeedbackProof
end
