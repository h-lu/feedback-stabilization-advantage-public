module

public import FeedbackRates.Proofs.ThreeChart

/-!
# A positive rational margin at the first knot of an increasing interpolant

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogGate
open Real (log)
open Mech
variable {a b r s x y u v t : ℝ}

/-- A lower bound for the first knot above 1, made out of rational operations alone. -/
def margin {𝕜 : Type} [Field 𝕜] (a b r : 𝕜) :=
  (r-1) * ((b⁻¹-1) / ((a-1)+(b⁻¹-1)))

theorem size (h : seriesData a b r s) (p : 1 < r) :
    0 < margin a b r ∧ margin a b r ≤ r-1 ∧
      margin a b r ≤ (r-1) / (a-1) * (b⁻¹-1) := by
  have c := sub_pos.mpr h.a1
  have d := sub_pos.mpr p
  have f := sub_pos.mpr ((one_lt_inv₀ h.pb).mpr h.b1)
  unfold margin
  refine ⟨by positivity,mul_le_of_le_one_right d.le ((div_le_one (by positivity)).2 ?_),?_⟩
  · exact le_add_of_nonneg_left c.le
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg d.le f.le) c (le_add_of_nonneg_right f.le)

theorem segment (h : seriesData a b r s) (p : 1 < r) (j : ℕ) :
    r ^ ⌊(j:ℝ)*nu a b⌋₊ ≤ atKnot a b r s j := by
  obtain ⟨w,⟨l,_⟩,e⟩ := convex_comb h j
  rw [e]
  simp only [knot,ite_eq_right p.ne']
  have c := pow_le_pow_right₀ p.le (Nat.le_add_right ⌊(j:ℝ)*nu a b⌋₊ 1)
  linarith only [mul_le_mul_of_nonneg_left c l]

theorem opening (h : seriesData a b r s) (p : 1 < r) :
    1 + margin a b r ≤ atKnot a b r s 1 := by
  obtain ⟨_,l,k⟩ := size h p
  by_cases e : ⌊((1:ℕ):ℝ)*nu a b⌋₊ = 0
  · simp only [atKnot,e,knot,ite_eq_right p.ne',pow_zero,pow_one,zero_add,div_one]
    exact add_le_add le_rfl k
  apply le_trans _ (segment h p 1)
  have z := pow_le_pow_right₀ p.le (Nat.one_le_iff_ne_zero.mpr e)
  rw [pow_one] at z
  linarith

theorem margin_bound (h : seriesData a b r s) (p : 1 < r) :
    1 / (1-s) + margin a b r ≤ star a b r s := by
  have e := hasSum_geometric_of_lt_one h.ps.le (h.small p.le)
  have d : ∀ i, s^i ≤ summand a b r s i :=
    fun i => le_mul_of_one_le_right (pow_nonneg h.ps.le _)
      ((one_le_pow₀ p.le).trans (segment h p (i+1)))
  have u := Summable.tsum_le_tsum (fun i => d (i+1))
    ((summable_nat_add_iff 1).mpr e.summable) ((summable_nat_add_iff 1).mpr (summable h))
  rw [one_div,← e.tsum_eq,← e.summable.sum_add_tsum_nat_add 1,
    star,← (summable h).sum_add_tsum_nat_add 1]
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero]
  have g : 1 + margin a b r ≤ summand a b r s 0 := by
    simpa only [summand,pow_zero,one_mul] using opening h p
  linarith

end LogGate
end FeedbackProof
end
