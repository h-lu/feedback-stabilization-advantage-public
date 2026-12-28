module

public import FeedbackRates.Proofs.CycleWeights

/-!
# The finite Jensen inequalities for balanced translations

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

def value (a b r s : ℝ) (p q : ℕ) (Z : ℕ → ℕ) :=
  ((∑ j ∈ Finset.range q, s^j * mean a b r s q Z (j+1)) +
    s^q * (if r = 1 then (p:ℝ) else 0)) / (1 - s^q * r^p)

namespace Spin

variable (z : Spin a b r s p q Z)
include z

theorem jensen (j : ℕ) : bend a r * atKnot a b r s j ≤ bend a r * mean a b r s q Z j := by
  rw [at_piece z.ok,← z.piece_avg,mean,avg,avg,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm,mul_left_comm (bend a r)]
  exact mul_le_mul_of_nonneg_left (support z.ok _ _) (z.prob_pos _).le

theorem average_lower (j : ℕ) (h : ∀ i, x ≤ knot r s (count Z i j)) : x ≤ mean a b r s q Z j := by
  rw [mean,avg]
  conv => lhs; rw [← one_mul x,← z.prob_sum j,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (z.prob_pos _).le

theorem average_upper (j : ℕ) (h : ∀ i, knot r s (count Z i j) ≤ x) : mean a b r s q Z j ≤ x := by
  rw [mean,avg]
  conv => rhs; rw [← one_mul x,← z.prob_sum j,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (z.prob_pos _).le

theorem mean_nn (j : ℕ) : 0 ≤ mean a b r s q Z j := z.average_lower j fun _ => z.ok.knot_nn _

theorem value_nn : 0 ≤ value a b r s p q Z := by
  have t := z.ok.ps
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (pow_pos t i).le (z.mean_nn _)) (mul_nonneg (pow_pos t _).le ?_))
      (sub_nonneg.mpr z.decay.le)
  split <;> positivity

theorem toward : bend a r * star a b r s ≤ bend a r * value a b r s p q Z := by
  rw [formula z.ok z.freq z.cyc.len,value,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff_of_pos_right (sub_pos.mpr z.decay),mul_add,mul_add,add_le_add_iff_right,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [summand,mul_left_comm,mul_left_comm (bend a r)]
  exact mul_le_mul_of_nonneg_left (z.jensen _) (pow_pos z.ok.ps _).le

theorem finite_upper (g : r < 1) (h : s < 1) : value a b r s p q Z ≤ 1/(1-s) := by
  have f (j : ℕ) : mean a b r s q Z j ≤ 1 :=
    z.average_upper _ fun i => by
      rw [knot,ite_eq_right g.ne]
      exact pow_le_one₀ z.ok.pr.le g.le
  have w : ∑ j ∈ Finset.range q, s^j * mean a b r s q Z (j+1) ≤ ∑ j ∈ Finset.range q, s^j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (pow_pos z.ok.ps _).le (f _)
  rw [value,ite_eq_right g.ne,mul_zero,add_zero,div_le_div_iff₀ (sub_pos.mpr z.decay) (sub_pos.mpr h),
    one_mul]
  have t := mul_le_of_le_one_right (pow_pos z.ok.ps q).le (pow_le_one₀ z.ok.pr.le g.le (n := p))
  exact (mul_le_mul_of_nonneg_right w (sub_nonneg.mpr h.le)).trans
    ((geom_sum_mul_neg s q).trans_le (sub_le_sub_left t _))

theorem finite_lower (g : 1 < r) : 1/(1-s) ≤ value a b r s p q Z := by
  have h := z.ok.small g.le
  have f (j : ℕ) : 1 ≤ mean a b r s q Z j :=
    z.average_lower _ fun i => by
      rw [knot,ite_eq_right g.ne']
      exact one_le_pow₀ g.le
  have w : ∑ j ∈ Finset.range q, s^j ≤ ∑ j ∈ Finset.range q, s^j * mean a b r s q Z (j+1) :=
    Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (pow_pos z.ok.ps _).le (f _)
  rw [value,ite_eq_right g.ne',mul_zero,add_zero,div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr z.decay),
    one_mul]
  have t := le_mul_of_one_le_right (pow_pos z.ok.ps q).le (one_le_pow₀ g.le (n := p))
  apply le_trans _ (mul_le_mul_of_nonneg_right w (sub_nonneg.mpr h.le))
  rw [geom_sum_mul_neg]
  exact sub_le_sub_left t _

end Spin

end Mech
end FeedbackProof
end
