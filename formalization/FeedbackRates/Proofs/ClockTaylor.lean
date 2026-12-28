module

public import FeedbackRates.Proofs.CyclicComparison
public import FeedbackRates.Proofs.QuadraticLine
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Taylor approximation of the removable part of the cyclic kernel

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

def regular (z : ℂ) : ℂ := (dslope Complex.exp 0 z)⁻¹

theorem regular_of_ne (h : u ≠ 0) : regular u = u/(Complex.exp u-1) := by
  rw [regular,dslope_of_ne _ h,slope_def_field,Complex.exp_zero,sub_zero,inv_div]

theorem regular_holo : DifferentiableOn ℂ regular (Metric.ball 0 ‖theta‖) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply ((analyticAt_cexp.dslope 0).differentiableAt.inv)
  by_cases h : z = 0
  · rw [h,dslope_same,Complex.deriv_exp,Complex.exp_zero]
    exact one_ne_zero
  rw [dslope_of_ne _ h,slope_def_field,Complex.exp_zero,sub_zero]
  apply div_ne_zero _ h
  apply sub_ne_zero.mpr
  intro e
  obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp e
  change z = (j:ℂ)*theta at hj
  have a : j ≠ 0 := fun b => h (by simp [hj,b])
  have b : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs a
  rw [Metric.mem_ball,dist_zero_right,hj,norm_mul,Complex.norm_intCast] at hz
  exact hz.not_ge (le_mul_of_one_le_left (norm_nonneg _) b)

def coefficient (k : ℕ) : ℂ := (k.factorial:ℂ)⁻¹ * iteratedDeriv k regular 0

theorem taylor (h : ‖u‖ < ‖theta‖) :
    HasSum (fun k => coefficient k * u^k) (regular u) := by
  refine (Complex.hasSum_taylorSeries_on_ball regular_holo
    (show u ∈ Metric.ball 0 ‖theta‖ by rwa [Metric.mem_ball,dist_zero_right])).congr_fun fun k => ?_
  rw [coefficient,sub_zero,smul_eq_mul,smul_eq_mul]
  ring

def partialSum (k : ℕ) (z : ℂ) := ∑ j ∈ Finset.range k, coefficient j * z^j

theorem taylor_uniform (p : 0 < ρ) (q : ρ < ‖theta‖) :
    ∃ σ B : ℝ, 0 < σ ∧ 0 ≤ B ∧ ∀ k : ℕ, ∀ u : ℂ, ‖u‖ ≤ ρ →
      ‖regular u - partialSum k u‖ ≤ B * exp (-(σ*k)) := by
  obtain ⟨s,a,b⟩ := exists_between q
  have c := p.trans a
  let σ := log (s/ρ)
  have d : 0 < σ := Real.log_pos ((one_lt_div p).mpr a)
  have e : exp σ * ρ = s := by rw [Real.exp_log (div_pos c p),div_mul_cancel₀ _ p.ne']
  let f := fun j : ℕ => ‖coefficient j * (s:ℂ)^j‖
  have hf : Summable f := (taylor (u:=(s:ℂ))
    (by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos c])).summable.norm
  refine ⟨σ,∑' j, f j,d,tsum_nonneg fun _ => norm_nonneg _,fun k z h => ?_⟩
  have hh := (hasSum_nat_add_iff' k).mpr (taylor (h.trans_lt q))
  have hk := (hasSum_nat_add_iff' k).mpr hf.hasSum
  have m := Real.exp_pos (σ*k)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ m,mul_comm]
  refine le_trans ?_ (sub_le_self _ (Finset.sum_nonneg (s:=Finset.range k)
    (f:=f) fun _ _ => norm_nonneg _))
  rw [← abs_of_pos m,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul]
  refine (hh.mul_left (exp (σ*k):ℂ)).norm_le_of_bounded hk fun j => ?_
  simp only [f,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos c,abs_of_pos m]
  rw [mul_left_comm,← e,mul_pow,← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr
    (by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) j]))
    (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity) (by positivity)) (norm_nonneg _)


theorem polynomial_rank [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) (k : ℕ) :
    (Matrix.of fun i j => partialSum k (f i+g j)).rank ≤ k := by
  refine le_trans (sum_rank (τ:=Fin k)
    (fun i l => f i ^ l.val)
    (fun l j => ∑ m ∈ Finset.range k, coefficient m * g j^(m-l.val) * (m.choose l.val:ℂ))
    ?_) (Fintype.card_fin k).le
  intro i j
  rw [of_apply,partialSum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [add_pow,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun l =>
    f i ^ l * (coefficient m * g j ^ (m-l) * (m.choose l:ℂ))) k]
  have v : m+1 ≤ k := Finset.mem_range.mp hm
  refine (Finset.sum_subset (Finset.range_mono v) ?_).trans (Finset.sum_congr rfl fun l _ => by ring)
  intro j' _ l
  have w : m < j' := le_of_not_gt (mt Finset.mem_range.mpr l)
  simp [Nat.choose_eq_zero_of_lt w]

end Clock

end Kummer
end FeedbackProof
end
