module

public import FeedbackRates.Proofs.ConeMoments

/-!
# Scaling the first nonzero moment along a sequence of nearby slopes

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

open Real (exp)
variable {q t α : ℕ → ℝ} {τ a : ℝ} {c : Coef}

theorem exp_remainder (k : ℕ) (h : Tendsto t atTop (𝓝 0))
    (p : Tendsto (fun n => q n * t n) atTop (𝓝 τ)) :
    Tendsto (fun n => q n ^ k * (exp (t n) -
      ∑ j ∈ Finset.range (k+1), (t n)^j/(j.factorial:ℝ))) atTop (𝓝 0) := by
  have g := (p.pow k).mul
    ((Real.exp_sub_sum_range_succ_isLittleO_pow k).tendsto_div_nhds_zero.comp h)
  rw [mul_zero] at g
  apply g.congr'
  filter_upwards with n
  simp only [Function.comp_apply,mul_pow]
  by_cases z : t n = 0
  · simp [z,zero_pow,Finset.sum_range_succ']
  rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero k z)]

def dev (i : Point) (x y : ℝ) (k : ℕ) := exp (wt x (-1) i*y) -
  ∑ j ∈ Finset.range (k+1), (wt x (-1) i*y)^j/(j.factorial:ℝ)

theorem scaled_dev (i : Point) (k : ℕ) (b : Tendsto α atTop (𝓝 a))
    (h : Tendsto t atTop (𝓝 0)) (p : Tendsto (fun n => q n * t n) atTop (𝓝 τ)) :
    Tendsto (fun n => q n ^ k * dev i (α n) (t n) k) atTop (𝓝 0) := by
  have w : Tendsto (fun n => wt (α n) (-1) i) atTop (𝓝 (wt a (-1) i)) :=
    (b.const_mul _).add_const _
  apply exp_remainder (t := fun n => wt (α n) (-1) i * t n)
    (τ := wt a (-1) i * τ) k (by simpa using w.mul h)
  exact (w.mul p).congr (fun n => mul_left_comm _ _ _)

theorem formula (c : Coef) (x y : ℝ) (k : ℕ) :
    value (exp (x*y)) (exp (-y)) c =
      (∑ i ∈ c.coeff.support, (c.coeff i:ℝ) * dev i x y k) +
      ∑ j ∈ Finset.range (k+1), moment c x j * y^j/(j.factorial:ℝ) := by
  have e (i : Point) : mono (exp (x*y)) (exp (-y)) i = exp (wt x (-1) i*y) := by
    rw [mono,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,wt_formula]
    congr 1
    ring
  rw [value,eval_sum]
  simp only [e,dev,moment,Finset.sum_mul,Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.range _),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_sub,Finset.mul_sum,mul_pow,← mul_div_assoc,← mul_assoc,sub_add_cancel]
  rfl

theorem scale_lim (b : Tendsto α atTop (𝓝 a)) (h : Tendsto t atTop (𝓝 0))
    (p : Tendsto (fun n => q n * t n) atTop (𝓝 τ))
    (k : ℕ) (l : ∀ᶠ n in atTop, ∀ j < k, moment c (α n) j = 0) :
    Tendsto (fun n => q n^k * value (exp (α n*t n)) (exp (-t n)) c) atTop
      (𝓝 (moment c a k * τ^k/(k.factorial:ℝ))) := by
  have g := tendsto_finsetSum c.coeff.support
    (fun i _ => (scaled_dev i k b h p).const_mul (c.coeff i:ℝ))
  simp only [mul_zero,Finset.sum_const_zero] at g
  have v := g.add ((((moment_cont c k).tendsto a).comp b).mul (p.pow k) |>.div_const (k.factorial:ℝ))
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [l] with n hn
  rw [formula c _ _ k,Finset.sum_range_succ,Finset.sum_eq_zero
    (s := Finset.range k) (fun j m => by rw [hn j (Finset.mem_range.mp m),zero_mul,zero_div])]
  simp only [Function.comp_apply,zero_add,mul_add,Finset.mul_sum,mul_pow]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  ring

end Cone
end FeedbackProof
end
