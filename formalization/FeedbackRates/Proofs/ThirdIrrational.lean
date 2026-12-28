module

public import FeedbackRates.Proofs.ThirdBound

/-!
# Elementary irrationality of the endpoint in the second three-dimensional example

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

theorem separation : Irrational (outcome (idx ξ)) := by
  rintro ⟨t,e⟩
  have pos : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).const_mul ((t.den:ℝ)*832)
  rw [mul_zero] at l
  obtain ⟨J,hJ⟩ := (l.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨p,q,g⟩ := good_exists half upper irr J
  obtain ⟨k,r⟩ := integer_outcome g
  let d := (((12:ℤ)^q * 3^p-1)*(4^q * 12^p-1))
  have m : (d:ℝ) = denom p q := by simp [d,A,B,denom,scaleD]
  have v : ((d*t.num - t.den*k:ℤ):ℝ) =
      (t.den:ℝ) * (denom p q * (outcome (idx ξ) - outcome (extIdx ξ p q))) := by
    push_cast
    rw [m,← e,← r,Rat.cast_def]
    field_simp
  obtain ⟨p₀,p₁⟩ := distance g
  have z : 0 < ((d*t.num - t.den*k:ℤ):ℝ) := v.symm ▸ mul_pos pos p₀
  have bad := int_zero (z := d*t.num - t.den*k) (by
    rw [abs_of_pos z,v]
    linarith only [hJ,mul_le_mul_of_nonneg_left p₁ pos.le])
  rw [bad,Int.cast_zero] at z
  exact z.false

theorem irrational : Irrational (star 4 (1/3) (1/3) (1/12) / 3) := by
  rintro ⟨t,e⟩
  apply separation
  refine ⟨(9/12:ℚ)*3*t,?_⟩
  push_cast
  rw [true_value,e]
  ring

theorem first : atKnot 4 (1/3) (1/3) (1/12) 1 < 1 := by
  have e : ⌊((1:ℕ):ℝ)*nu 4 (1/3)⌋₊ = 0 := by
    apply Nat.floor_eq_on_Ico
    simp only [Nat.cast_zero,Nat.cast_one,one_mul,zero_add]
    exact ⟨valid.freq.le,upper⟩
  rw [atKnot]
  simp only [e]
  norm_num [knot]

theorem max_value : star 4 (1/3) (1/3) (1/12) < 12/11 := by
  have t := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num)
  apply lt_of_lt_of_eq _ (show (∑' j : ℕ, (1/12:ℝ)^j) = 12/11 by rw [t.tsum_eq]; norm_num)
  refine Summable.tsum_lt_tsum ?_ (i := 0) ?_ (summable valid) t.summable
  · intro j
    have e (i : ℕ) : knot (1/3) (1/12) i ≤ 1 := by
      rw [knot,ite_eq_right (by norm_num)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_right (by positivity) (value_bounds valid (j+1)
      (fun i _ => valid.knot_nn i) (fun i _ => e i)).2
  simpa only [summand,pow_zero,one_mul] using first

end SpecialEnd
end FeedbackProof
end
