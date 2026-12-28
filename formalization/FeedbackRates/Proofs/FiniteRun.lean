module

public import FeedbackRates.Proofs.RunLimits

/-!
# The single-run limit below the middle and exterior thresholds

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

variable {P Q : ℕ → ℕ} {B : ℕ → ℝ}

def mainSum (a b r s : ℝ) (p q : ℕ) :=
  ∑ j ∈ Finset.range q, s^j * mean a b r s q (singleRun p q) (j+1)

def initialSum (r s : ℝ) (q : ℕ) :=
  (∑ j ∈ Finset.range q, s^j)*knot r s 0

def finite (r s : ℝ) := (1-s)⁻¹*knot r s 0

theorem main_error (z : Spin a b r s p q (singleRun p q)) :
    |mainSum a b r s p q - initialSum r s q| ≤ (q:ℝ)*((p:ℝ)+2)*cap a b r s^q/s := by
  rw [mainSum,initialSum,Finset.sum_mul,← Finset.sum_sub_distrib,le_div_iff₀' z.ok.ps]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) z.ok.ps.le)
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i hi => run_one z (Finset.mem_range.mp hi))).trans_eq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]

theorem end_eq (l : r < a) (m : s < 1) :
    otherEnd a r s = ↑(finite r s) := by
  by_cases e : r = 1
  · simp [otherEnd,e,finite,knot]
  simp [otherEnd,e,finite,knot,l,m,one_div]

namespace Approx
variable (t : Approx a b r s P Q B)
include t

theorem run_lim (l : r < a) (m : s < 1) :
    Tendsto (fun n => value a (B n) r s (P n) (Q n) (singleRun (P n) (Q n))) atTop
      (𝓝 (finite r s)) := by
  have c : Tendsto (fun n => mainSum a (B n) r s (P n) (Q n)-initialSum r s (Q n))
      atTop (𝓝 0) := by
    have nn : ∀ᶠ n in atTop, 0 ≤ cap a (B n) r s := by
      filter_upwards [t.ep] with i h
      exact cap_nn h.ok
    have w := (t.poly t.limit_cap (cap_lt t.ok l m) nn 1).div_const s
    simp only [zero_div,pow_one] at w
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using w.neg) w
    · filter_upwards [t.ep] with i h
      exact (abs_le.mp (main_error h)).1
    filter_upwards [t.ep] with i h
    exact (abs_le.mp (main_error h)).2
  have init : Tendsto (fun n => initialSum r s (Q n)) atTop (𝓝 (finite r s)) :=
    ((hasSum_geometric_of_lt_one t.ok.ps.le m).tendsto_sum_nat.comp t.nq).mul_const _
  have k := (((c.add init).add (t.r_one m))).div
    ((tendsto_const_nhds (x := 1)).sub t.middle) (by norm_num)
  simpa only [value,mainSum,zero_add,add_zero,sub_add_cancel,sub_zero,div_one]
    using! k

end Approx

end Mech
end FeedbackProof
end
