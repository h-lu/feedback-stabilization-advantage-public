module

public import FeedbackRates.Proofs.KnotSeries

/-!
# Geometric summation with a drift in the repeated-diagonal case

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
variable {a b r s c d' u v x y z : ℝ} {i j l n p q : ℕ}

theorem positive_rat (hx : 0 < x) (h : ¬ Irrational x) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (q:ℝ) * x = p := by
  obtain ⟨u,rfl⟩ := not_not.mp h
  have e := Rat.num_pos.mpr (Rat.cast_pos.mp hx)
  refine ⟨u.num.natAbs,u.den,Int.natAbs_pos.mpr e.ne',u.den_pos,?_⟩
  rw [Rat.cast_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr u.den_pos.ne'),
    ← Int.cast_natCast u.num.natAbs,Int.natAbs_of_nonneg e.le]

theorem negative_irr {p q : ℕ} (hq : 0 < q) (e : (q:ℝ)*x = p) : ¬ Irrational x := by
  refine not_not.mpr ⟨(p:ℚ)/q,?_⟩
  push_cast
  exact (div_eq_iff (by positivity : (q:ℝ) ≠ 0)).mpr (e.symm.trans (mul_comm _ _))

variable (h : seriesData a b r s)
include h

theorem balance_iff (p q : ℕ) :
    (q:ℝ) * nu a b = p ↔ a^p * b^q = 1 := by
  rw [← Real.rpow_right_inj h.pa h.a1.ne',h.power,Real.rpow_natCast,
    mul_eq_one_iff_eq_inv₀ (pow_pos h.pb q).ne',eq_comm]

theorem small_power (e : (q:ℝ)*nu a b = p) (hq : 0 < q) : s^q * r^p < 1 := by
  have l := pow_lt_one₀ h.prod_pos.le h.decay hq.ne'
  rwa [mul_pow,← Real.rpow_mul_natCast h.pr.le,mul_comm (nu a b),e,Real.rpow_natCast] at l

theorem periodic (e : (q:ℝ)*nu a b = p) (j : ℕ) :
    atKnot a b r s (j+q) =
      r^p * atKnot a b r s j + (if r = 1 then (1-s)*p else 0) := by
  have E : (b ^ q)⁻¹ = a^p := by rw [← h.power,e,Real.rpow_natCast]
  have f (m : ℕ) : knot r s (m+p) = r^p * knot r s m + (if r = 1 then (1-s)*p else 0) := by
    by_cases e : r = 1
    · subst r
      simp [knot,mul_add]
    simp [knot,e,pow_add,mul_comm]
  let k := ⌊(j:ℝ)*nu a b⌋₊
  have t : (b^(j+q))⁻¹/a^(k+p) = (b^j)⁻¹/a^k := by
    rw [pow_add,mul_inv,E,pow_add,mul_div_mul_right _ _ (pow_pos h.pa p).ne']
  simp only [atKnot,Nat.cast_add,add_mul,e,Nat.floor_add_natCast
    (mul_nonneg (Nat.cast_nonneg j) h.freq.le)]
  change knot r s (k+p) + (knot r s (k+p+1)-knot r s (k+p))/(a-1)*
    ((b^(j+q))⁻¹/a^(k+p)-1) = _
  rw [t,show k+p+1=k+1+p by omega,f,f]
  unfold k
  ring

theorem formula (e : (q:ℝ)*nu a b = p) (hq : 0 < q) :
    star a b r s =
      ((∑ j ∈ Finset.range q, summand a b r s j) + s^q * (if r = 1 then (p:ℝ) else 0)) /
        (1 - s^q * r^p) := by
  let D := if r = 1 then (1-s)*p else 0
  let C := if r = 1 then (p:ℝ) else 0
  have t : HasSum (fun j : ℕ => s^j*D) C := by
    by_cases g : r = 1
    · have lt := h.small g.ge
      have l := (hasSum_geometric_of_lt_one h.ps.le lt).mul_right D
      convert l using 1
      simp only [D,C,ite_eq_left g]
      field_simp [sub_pos.mpr lt]
    simp [C,D,g]
  have z : HasSum (fun j => summand a b r s (j+q))
      (s^q*r^p*star a b r s + s^q*C) := by
    apply ((((summable h).hasSum).mul_left (s^q*r^p)).add (t.mul_left (s^q))).congr_fun
    intro j
    simp only [summand,pow_add,show j+q+1=j+1+q by omega,periodic h e,D]
    ring
  have f := (summable h).sum_add_tsum_nat_add q
  rw [z.tsum_eq] at f
  rw [eq_div_iff (sub_pos.mpr (small_power h e hq)).ne']
  change _ + (_ * star a b r s + _ * C) = star a b r s at f
  unfold C at f
  linarith only [f]

end Mech
end FeedbackProof
end
