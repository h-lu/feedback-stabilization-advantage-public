module

public import FeedbackRates.Proofs.Trajectory
public import FeedbackRates.Proofs.StrictCost

/-!
# Sharp directional costs and intermediate scales

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Plane
open Real (exp log)
variable {B : Family m 2} {c b : Vec m} {s t u r a h D ε δ : ℝ} {w v : Word m} {x : Vec 2} {n : ℕ}

variable [NeZero m]

theorem strict_K (g : unimod B) (s : F (scale B c) < L (scale B c)) :
    K B c = ↑(log (F (scale B c))) := by
  refine le_antisymm ?_ (F_le_K g c)
  by_contra! b
  have f := Real.log_lt_log (F_pos g c) s
  obtain ⟨t,l,u⟩ := EReal.exists_between_coe_real (lt_min b (EReal.coe_lt_coe f))
  obtain ⟨v,d⟩ := lt_min_iff.mp u
  apply v.not_ge
  apply le_of_lt
  apply (K_lt g).mpr
  intro x hx
  have lt := EReal.coe_lt_coe_iff.mp d
  obtain ⟨w,n,h,p⟩ := separated_prefix g hx (EReal.coe_lt_coe_iff.mp l) lt
  exact ⟨w,n,h.trans (mul_neg_of_neg_of_pos (by linarith) (length_pos n)),p⟩

theorem ray_feedback (g : unimod B) (ps : 0 ≤ s) (st : s ≤ t) (pt : 0 < t)
    (b : 0 < gap B c t) :
    log (F (ray B c s)) ≤ (1+s/t)/2 * log (F (ray B c t)) -
      (1-s/t)/2 * ell B c t := by
  obtain ⟨f,l,q⟩ := ray_positive g c t
  have low : log (F (ray B c t)) < ell B c t := Real.log_lt_log f (q.mp b)
  have a := div_nonneg ps pt.le
  have d := (div_le_one pt).mpr st
  obtain ⟨x,hx,miss⟩ := (le_F_iff eucl_norm (ray_positive g c s).1.le).mp le_rfl
  have aux (v : ℝ) (h : log (F (ray B c t)) < v) (u : v < ell B c t) :
      log (F (ray B c s)) ≤ (1+s/t)/2 * v - (1-s/t)/2 * ell B c t := by
    obtain ⟨w,n,h₁,h₂⟩ := separated_prefix g hx (c := fun i => t*c i) h u
    rw [cost_mul] at h₂
    have m := miss w n
    rw [ray,scaled_dir g _ hx,cost_mul,← Real.log_le_log_iff
      (pow_pos (F_pos g _) _) (Real.exp_pos _),Real.log_pow,Real.log_exp] at m
    change directional B x w < (v-ell B c t)/2*w.length at h₁
    apply le_of_mul_le_mul_right _ (length_pos n)
    have y := mul_le_mul_of_nonneg_left h₂.le a
    have z := mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr d)
    have eq : s/t * (t * cost c w) = s * cost c w := by field_simp
    rw [mul_add,eq] at y
    unfold ray
    linarith only [m,y,z]
  apply ge_of_tendsto (f := fun v => (1+s/t)/2 * v - (1-s/t)/2 * ell B c t)
    (show Tendsto _ (𝓝[>] (log (F (ray B c t)))) _ from
      (show Continuous (fun v : ℝ => (1+s/t)/2 * v - (1-s/t)/2 * ell B c t) by fun_prop).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds low)]
    with v h u
  exact aux v h u

end Plane
end FeedbackProof
end
