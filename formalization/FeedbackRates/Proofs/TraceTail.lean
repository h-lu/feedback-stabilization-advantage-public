module

public import FeedbackRates.Proofs.GeometricTraces

/-!
# Simultaneous error bounds after two matching periods

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace SpecialEnd
open Real (log exp)
variable {a b r s c d' u v x y z : ℝ} {i j l n p q : ℕ}
open Mech

variable {U V J : ℕ} (hu : 4 ≤ U) (hv : 1 ≤ V) (tv : V ≤ 12) (g : Good x p q J)
include g

theorem floor_tail (j : ℕ) : p+p ≤ idx x (j+2*q) + 1 := by
  have h := below_idx x (j+2*q)
  have k : (p:ℝ)+p < (idx x (j+2*q):ℝ)+2 := by
    push_cast at h
    nlinarith [(abs_lt.mp g.small).1,g.pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) g.pos.le]
  have r : p+p < idx x (j+2*q)+2 := by exact_mod_cast k
  omega

theorem model_tail (j : ℕ) : p+p ≤ extIdx x p q (j+2*q) + 1 := by
  rw [two_mul,← Nat.add_assoc,g.shift,g.shift]
  omega

include hu hv tv

omit g in
theorem scaled_part {f : ℕ → ℕ} (k : p+p ≤ f (j+2*q) + 1) :
    (scaleD U V q p) ^ 2 * part U V f (j+2*q) ≤ 12 * (1/4:ℝ)^j := by
  have l := scale_gt hu hv (Nat.succ_pos (j+2*q)) (f (j+2*q))
  have z : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have y : (1:ℝ) ≤ V := by exact_mod_cast hv
  have m : (V:ℝ) ≤ 12 := by exact_mod_cast tv
  have w : (scaleD U V q p)^2 * 4^j ≤
      scaleD U V (j+2*q+1) (f (j+2*q)) * (V:ℝ) := by
    rw [sq,← scale_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (scale_le hu hv j 0) (by unfold scaleD; positivity))
    rw [← scale_mul,Nat.add_zero,scaleD,scaleD,mul_assoc,← pow_succ]
    exact mul_le_mul (pow_le_pow_right₀ z (show q+q+j ≤ j+2*q+1 by omega))
      (pow_le_pow_right₀ y k) (by positivity) (by positivity)
  rw [part,one_div,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀
    (zero_lt_one.trans l) (by positivity),mul_comm 12]
  exact w.trans (mul_le_mul_of_nonneg_left m (zero_lt_one.trans l).le)

omit g in
theorem trace_tail {f : ℕ → ℕ} (k : ∀ j, p+p ≤ f (j+2*q) + 1) :
    scaleD U V q p ^ 2 * (∑' j, part U V f (j+(2*q+J))) ≤ 16 * (1/4:ℝ)^J := by
  have t := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left
    (12 * (1/4:ℝ)^J)
  have s := (summable_nat_add_iff (2*q+J)).mpr (sum_part hu hv f)
  rw [← tsum_mul_left]
  refine (Summable.tsum_le_tsum (g := fun j => 12*(1/4:ℝ)^J*(1/4:ℝ)^j) ?_
    (s.mul_left _) t.summable).trans_eq ?_
  · intro j
    rw [show j+(2*q+J) = J+j+2*q by omega,mul_assoc,← pow_add]
    exact scaled_part hu hv tv (k (J+j))
  rw [t.tsum_eq]
  ring

theorem error :
    scaleD U V q p ^ 2 *
    |(∑' j, part U V (idx x) j) - (∑' j, part U V (extIdx x p q) j)| ≤ 16 * (1/4:ℝ)^J := by
  have e : (∑ j ∈ Finset.range (2*q+J), part U V (idx x) j) =
      ∑ j ∈ Finset.range (2*q+J), part U V (extIdx x p q) j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [part,part,g.start (Finset.mem_range.mp hj)]
  rw [← (sum_part hu hv (idx x)).sum_add_tsum_nat_add (2*q+J),
    ← (sum_part hu hv (extIdx x p q)).sum_add_tsum_nat_add (2*q+J),e,add_sub_add_left_eq_sub,
    ← abs_of_nonneg (sq_nonneg (scaleD U V q p)),← abs_mul,mul_sub,abs_sub_le_iff]
  have m (f : ℕ → ℕ) : 0 ≤ scaleD U V q p ^ 2 * (∑' j, part U V f (j+(2*q+J))) :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun j => part_nn hu hv _ _)
  exact ⟨(sub_le_self _ (m _)).trans (trace_tail hu hv tv (floor_tail g)),
    (sub_le_self _ (m _)).trans (trace_tail hu hv tv (model_tail g))⟩

end SpecialEnd
end FeedbackProof
end
