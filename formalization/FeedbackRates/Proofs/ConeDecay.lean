module

public import FeedbackRates.Proofs.ConeTaylor

/-!
# Decay faster than any polynomial along a height scale

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {q f g a b : ℕ → ℝ} {v c γ β : ℝ}

def Fast (q f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => q n ^ k * f n) atTop (𝓝 0)

namespace Fast

theorem lim (t : Fast q f) : Tendsto f atTop (𝓝 0) := by simpa using t 0

theorem zero (q : ℕ → ℝ) : Fast q fun _ => 0 := fun k => by simp

theorem congr (h : Fast q f) (e : ∀ᶠ n in atTop, f n = g n) : Fast q g := by
  intro k
  exact (h k).congr' (e.mono fun _ h => congrArg (_ * ·) h)

theorem add (h : Fast q f) (t : Fast q g) : Fast q fun n => f n + g n := by
  intro k
  simpa only [mul_add,add_zero] using (h k).add (t k)

theorem sub (h : Fast q f) (t : Fast q g) : Fast q fun n => f n - g n := by
  intro k
  simpa only [mul_sub,sub_zero] using (h k).sub (t k)

theorem mul (h : Fast q f) (t : Tendsto g atTop (𝓝 v)) : Fast q fun n => f n * g n := by
  intro k
  simpa only [mul_assoc,zero_mul] using (h k).mul t

theorem finite (s : Finset ι) (p : ι → ℕ → ℝ) (t : ∀ i ∈ s, Fast q (p i)) :
    Fast q fun n => ∑ i ∈ s, p i n := by
  intro k
  simpa only [Finset.mul_sum,Finset.sum_const_zero] using tendsto_finsetSum s (fun i hi => t i hi k)

theorem of_le (h : Fast q f) (t : ∀ᶠ n in atTop, |g n| ≤ |f n|) : Fast q g := by
  intro k
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp (h k))
  filter_upwards [t] with n ht
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem decay (h : Tendsto q atTop atTop) (p : 0 < c) :
    Fast q fun n => exp (-(q n * c)) := by
  intro k
  have g := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (h.atTop_mul_const p)).div_const (c^k)
  rw [zero_div] at g
  apply g.congr
  intro n
  simp only [Function.comp_apply,mul_pow]
  field_simp

theorem varying (h : Tendsto q atTop atTop) (p : 0 < c) (t : Tendsto a atTop (𝓝 c)) :
    Fast q fun n => exp (-(q n * a n)) := by
  apply (decay h (half_pos p)).of_le
  filter_upwards [h.eventually (eventually_ge_atTop 0),t.eventually (lt_mem_nhds
    (show c/2 < c by linarith))] with n u w
  rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (le_of_lt w) u

theorem weaken (h : Tendsto q atTop atTop)
    (t : Fast q fun n => exp (q n * a n) * f n) (p : ∀ᶠ n in atTop, b n ≤ a n) :
    Fast q fun n => exp (q n * b n) * f n := by
  apply t.of_le
  filter_upwards [h.eventually (eventually_ge_atTop 0),p] with n u w
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left w u)) (abs_nonneg _)

theorem power_error (t : Fast q fun n => a n * (f n - g n))
    (r : Tendsto f atTop (𝓝 c)) (s : Tendsto g atTop (𝓝 v)) (k : ℕ) :
    Fast q fun n => a n * (f n ^ k - g n ^ k) := by
  induction k with
  | zero => simpa using Fast.zero q
  | succ k ih =>
    apply ((ih.mul r).add (t.mul (s.pow k))).congr
    exact Eventually.of_forall fun _ => by ring

end Fast

end Cone
end FeedbackProof
end
