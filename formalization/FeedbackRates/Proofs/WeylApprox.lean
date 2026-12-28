module

public import FeedbackRates.Proofs.WeylHolomorphic

/-!
# Uniform exponential accuracy on interior circles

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

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

def coef (v : ℂ) (j : ℕ) : ℂ :=
  (j.factorial:ℂ)⁻¹ * iteratedDeriv j (quotient v) 0

theorem power_series (h : ‖u‖ < ‖theta‖) (v : ℂ) :
    HasSum (fun k => coef v k * u^k) (quotient v u) := by
  refine (Complex.hasSum_taylorSeries_on_ball (quotient_holo v)
    (show u ∈ Metric.ball 0 ‖theta‖ by rwa [Metric.mem_ball,dist_zero_right])).congr_fun fun k => ?_
  rw [coef,sub_zero,smul_eq_mul,smul_eq_mul]
  ring

def polynomial (v : ℂ) (k : ℕ) (z : ℂ) := ∑ j ∈ Finset.range k, coef v j * z^j

theorem majorant (p : 0 < ρ) (q : ρ < R) (r : R < ‖theta‖)
    (a : ∀ z ∈ Metric.sphere (0:ℂ) R, ‖quotient v z‖ ≤ B) (b : 0 ≤ B) (u₀ : ‖u‖ ≤ ρ)
    (k : ℕ) : ‖coef v k * u^k‖ ≤ B * (ρ/R)^k := by
  have P := p.trans q
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k P
    ((quotient_holo v).diffContOnCl_ball (Metric.closedBall_subset_ball r)) a
  have f : 0 < (k.factorial:ℝ) := by positivity
  rw [coef,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ ((k.factorial:ℝ)⁻¹ * (k.factorial * B / R^k)) * ρ^k := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) u₀ k) (by positivity) (by positivity)
    _ = _ := by
      rw [div_pow]
      field_simp

theorem uniform (p : 0 < ρ) (q : ρ < ‖theta‖) :
    ∃ σ B : ℝ, 0 < σ ∧ 0 ≤ B ∧ ∀ v : ℂ, ∀ k : ℕ, ∀ u : ℂ, ‖u‖ ≤ ρ →
      ‖quotient v u - polynomial v k u‖ ≤ B * exp ‖v‖ * exp (-(σ*k)) := by
  obtain ⟨R,r,s⟩ := exists_between q
  have hR := p.trans r
  obtain ⟨B,b,B₁⟩ := circle hR s
  let t := ρ/R
  have ht : 0 < t := div_pos p hR
  have e : t < 1 := (div_lt_one hR).mpr r
  have j := (hasSum_geometric_of_lt_one ht.le e)
  refine ⟨-log t,B*(1-t)⁻¹,neg_pos.mpr (Real.log_neg ht e),
    mul_nonneg b (inv_nonneg.mpr (sub_nonneg.mpr e.le)),fun v k z h => ?_⟩
  have a := (hasSum_nat_add_iff' k).mpr (power_series (h.trans_lt q) v)
  have c := j.mul_left (B*exp ‖v‖*t^k)
  have d : exp (-(-log t*k)) = t^k := by
    rw [neg_mul,neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log ht]
  rw [d,show B*(1-t)⁻¹*exp ‖v‖*t^k = B*exp ‖v‖*t^k*(1-t)⁻¹ by ring]
  refine a.norm_le_of_bounded c fun i => ?_
  have f := majorant p r s (B₁ v) (by positivity) h (i+k)
  rw [pow_add (ρ/R)] at f
  exact f.trans_eq (by dsimp [t]; ring)

theorem polynomial_rank [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) (v : ℂ) (k : ℕ) :
    (Matrix.of fun i j => polynomial v k (f i+g j)).rank ≤ k := by
  refine le_trans (sum_rank (τ:=Fin k)
    (fun i l => f i ^ l.val)
    (fun l j => ∑ m ∈ Finset.range k, coef v m * g j^(m-l.val) * (m.choose l.val:ℂ))
    ?_) (Fintype.card_fin k).le
  intro i j
  rw [of_apply,polynomial]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [add_pow,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun l =>
    f i ^ l * (coef v m * g j ^ (m-l) * (m.choose l:ℂ))) k]
  have v : m+1 ≤ k := Finset.mem_range.mp hm
  refine (Finset.sum_subset (Finset.range_mono v) ?_).trans (Finset.sum_congr rfl fun l _ => by ring)
  intro j' _ l
  have w : m < j' := le_of_not_gt (mt Finset.mem_range.mpr l)
  simp [Nat.choose_eq_zero_of_lt w]

end Weyl

end Clock

end Kummer
end FeedbackProof
end
