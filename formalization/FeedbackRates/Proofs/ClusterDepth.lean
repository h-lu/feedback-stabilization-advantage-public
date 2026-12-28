module

public import FeedbackRates.Proofs.ScalePersistence

/-!
# A truncated logarithmic weight for the roots of an integer polynomial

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

def depth (K : ℝ) (z w : ℂ) := -log (min 1 (max (exp (-K)) ‖z-w‖))

def total (K : ℝ) (z : ℂ) (s : Multiset ℂ) := (s.map (depth K z)).sum

theorem depth_pos (K : ℝ) (z w : ℂ) : 0 ≤ depth K z w := by
  unfold depth
  exact neg_nonneg.mpr (Real.log_nonpos (by positivity) (min_le_left _ _))

theorem depth_le (k : 0 ≤ K) (z w : ℂ) : depth K z w ≤ K := by
  have l : exp (-K) ≤ min 1 (max (exp (-K)) ‖z-w‖) := le_min
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr k)) (le_max_left _ _)
  have v := Real.log_le_log (Real.exp_pos _) l
  rw [Real.log_exp] at v
  exact neg_le.mp v

theorem exp_depth (K : ℝ) (z w : ℂ) :
    exp (-depth K z w) = min 1 (max (exp (-K)) ‖z-w‖) := by
  rw [depth,neg_neg,Real.exp_log (by positivity)]

theorem total_empty : total K z 0 = 0 := by simp [total]

theorem total_cons (w : ℂ) (s : Multiset ℂ) :
    total K z (w ::ₘ s) = depth K z w + total K z s := by simp [total]

theorem total_nn : 0 ≤ total K z s := by
  induction s using Multiset.induction_on with
  | empty => exact total_empty.ge
  | cons u s h => rw [total_cons]; exact add_nonneg (depth_pos _ _ _) h

def scale (w : ℂ) := max 1 ‖w‖

theorem scale_ge (w : ℂ) : 1 ≤ scale w := le_max_left _ _
theorem scale_pos (w : ℂ) : 0 < scale w := zero_lt_one.trans_le (scale_ge w)

theorem local_bound {r : ℝ} (h : r ≤ depth K z a) (p : 0 < r) :
    ‖z-a‖ ≤ exp (-r) := by
  have k := Real.exp_le_exp.mpr (neg_le_neg h)
  rw [exp_depth] at k
  have v := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p)
  exact (le_max_right _ _).trans ((min_le_iff.mp k).resolve_left v.not_ge)

theorem pair_bound (k : 0 < K) (z a b : ℂ) :
    ‖a-b‖ ≤ 2 * scale a * scale b * exp (-(depth K z a/K * depth K z b)) := by
  have s : 0 ≤ depth K z a/K := div_nonneg (depth_pos _ _ _) k.le
  have l : depth K z a/K * depth K z b ≤ depth K z a :=
    (mul_le_mul_of_nonneg_left (depth_le k.le _ _) s).trans (le_of_eq (div_mul_cancel₀ _ k.ne'))
  have m : depth K z a/K * depth K z b ≤ depth K z b :=
    mul_le_of_le_one_left (depth_pos _ _ _) ((div_le_one k).mpr (depth_le k.le _ _))
  have e : 1 ≤ scale a * scale b := one_le_mul_of_one_le_of_one_le (scale_ge a) (scale_ge b)
  rcases lt_or_ge 0 (depth K z a/K * depth K z b) with p|p
  · have v : ‖a-b‖ ≤ ‖z-a‖ + ‖z-b‖ := by
      simpa [norm_sub_rev a z] using norm_add_le (a-z) (z-b)
    have j := mul_le_mul_of_nonneg_right e (Real.exp_pos (-(depth K z a/K * depth K z b))).le
    linarith only [v,local_bound l p,local_bound m p,j]
  · have v : ‖a‖ ≤ scale a * scale b :=
      (le_max_right _ _).trans (le_mul_of_one_le_right (scale_pos a).le (scale_ge b))
    have w : ‖b‖ ≤ scale a * scale b :=
      (le_max_right _ _).trans (le_mul_of_one_le_left (scale_pos b).le (scale_ge a))
    exact le_trans (by linarith [norm_sub_le a b])
      (le_mul_of_one_le_right (by linarith) (Real.one_le_exp_iff.mpr (neg_nonneg.mpr p)))

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
