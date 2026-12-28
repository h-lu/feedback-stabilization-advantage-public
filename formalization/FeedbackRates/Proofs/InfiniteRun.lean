module

public import FeedbackRates.Proofs.FiniteRun

/-!
# Divergence of the single-run value in the two unbounded cases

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

section
variable (z : Spin a b r s p q (singleRun p q))
include z

theorem main_le : mainSum a b r s p q ≤ value a b r s p q (singleRun p q) := by
  have h := z.ok
  have ns : 0 ≤ mainSum a b r s p q := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_pos h.ps _).le (z.mean_nn _)
  rw [value,le_div_iff₀ (sub_pos.mpr z.decay)]
  refine (mul_le_of_le_one_right ns (sub_le_self _ (mul_pos (pow_pos h.ps _)
    (pow_pos h.pr _)).le)).trans (le_add_of_nonneg_right (mul_nonneg (pow_pos h.ps _).le ?_))
  split <;> positivity

theorem large_s (u : 1 ≤ s) :
    ((q-1:ℕ):ℝ)*(1-b) ≤ value a b r s p q (singleRun p q) := by
  have h := z.ok
  have e : r < 1 := lt_of_not_ge (fun k => u.not_gt (h.small k))
  apply le_trans _ (main_le z)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le q 1)) (fun i _ _ =>
      mul_nonneg (pow_pos h.ps i).le (z.mean_nn (i+1))))
  conv => lhs; rw [← nsmul_eq_mul,← Finset.card_range (q-1),← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  have l := Finset.mem_range.mp hi
  apply le_trans _ (le_mul_of_one_le_left (z.mean_nn _) (one_le_pow₀ u))
  rw [run_mean z (by omega),knot,knot,ite_eq_right e.ne,ite_eq_right e.ne,pow_zero]
  have w := (frac_upper z (show i+1 ≤ q by omega)).trans
    (pow_le_of_le_one h.pb.le h.b1.le (by omega))
  linarith only [w,mul_nonneg (pow_pos h.pr p).le (frac_nn z (i+1))]

theorem large_r (u : a < r) :
    (r/a)^p*(b⁻¹-1) ≤ value a b r s p q (singleRun p q) := by
  have h := z.ok
  have e := h.a1.trans u
  have g : (r/a)^p ≤ (r^p-1)/(a^p-1) := by
    rw [div_pow,div_le_div_iff₀ (pow_pos h.pa _) (sub_pos.mpr (sq_gt z))]
    linarith only [pow_le_pow_left₀ h.pa.le u.le p]
  have w := mul_le_mul_of_nonneg_right g
    (sub_nonneg.mpr ((one_le_inv₀ h.pb).mpr h.b1.le))
  apply le_trans _ (main_le z)
  apply le_trans _ (Finset.single_le_sum (f := fun i => s^i*mean a b r s q (singleRun p q) (i+1))
    (fun i _ => mul_nonneg (pow_pos h.ps i).le (z.mean_nn _)) (Finset.mem_range.mpr z.cyc.len))
  rw [pow_zero,one_mul,run_mean z z.cyc.len,knot,knot,ite_eq_right e.ne',ite_eq_right e.ne',
    pow_zero,fraction,pow_one]
  apply w.trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith

end

namespace Approx
variable (t : Approx a b r s P Q B)
include t

theorem diverge (g : a < r ∨ 1 ≤ s) :
    Tendsto (fun n => value a (B n) r s (P n) (Q n) (singleRun (P n) (Q n))) atTop atTop := by
  rcases g with h|h
  · have r := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div t.ok.pa).mpr h)).comp t.np
    have m := r.atTop_mul_pos (sub_pos.mpr ((one_lt_inv₀ t.ok.pb).mpr t.ok.b1))
      ((t.nb.inv₀ t.ok.pb.ne').sub_const 1)
    apply tendsto_atTop_mono' atTop _ m
    filter_upwards [t.ep] with i y
    exact large_r y h
  have q : Tendsto (fun n => Q n - 1) atTop atTop :=
    tendsto_atTop.mpr fun k => by
      filter_upwards [t.nq.eventually (eventually_ge_atTop (k+1))] with i e
      omega
  have r := (tendsto_natCast_atTop_atTop.comp q).atTop_mul_pos (sub_pos.mpr t.ok.b1)
    ((tendsto_const_nhds (x := 1)).sub t.nb)
  apply tendsto_atTop_mono' atTop _ r
  filter_upwards [t.ep] with i y
  exact large_s y h

end Approx

end Mech
end FeedbackProof
end
