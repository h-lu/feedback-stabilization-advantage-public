module

public import FeedbackRates.Proofs.ThirdFrequency

/-!
# An integer times a strictly positive error for the endpoint with bases three and four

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

def outcome (f : ℕ → ℕ) := ∑' j, score f j

theorem eval (f : ℕ → ℕ) : HasSum (score f)
    (11 * (∑' j, part 12 3 f j) - 2 * (∑' j, part 4 12 f j)) :=
  (((sum_part (by decide : 4 ≤ 12) (by decide : 1 ≤ 3) f).hasSum).mul_left 11).sub
    (((sum_part (by decide : 4 ≤ 4) (by decide : 1 ≤ 12) f).hasSum).mul_left 2)

theorem true_value :
    outcome (idx ξ) = 9/12 * star 4 (1/3) (1/3) (1/12) :=
  (((summable valid).hasSum.mul_left (9/12)).congr_fun selected).tsum_eq

abbrev A (p q : ℕ) := scaleD 12 3 q p
abbrev B (p q : ℕ) := scaleD 4 12 q p

def denom (p q : ℕ) := (A p q-1)*(B p q-1)

variable {J : ℕ} (g : Good ξ p q J)
include g

theorem less : outcome (extIdx ξ p q) < outcome (idx ξ) := by
  obtain ⟨j,e⟩ := g.diff
  refine Summable.tsum_lt_tsum ?_ (strict_score e) (eval _).summable (eval _).summable
  intro i
  by_cases u : extIdx ξ p q i = idx ξ i
  · simp [score,part,u]
  exact (strict_score u).le

theorem integer_outcome :
    ∃ k : ℤ, denom p q * outcome (extIdx ξ p q) = k := by
  obtain ⟨i,e⟩ := part_int (by decide : 4 ≤ 12) (by decide : 1 ≤ 3) g
  obtain ⟨j,t⟩ := part_int (by decide : 4 ≤ 4) (by decide : 1 ≤ 12) g
  refine ⟨11*i*((4:ℤ)^q*12^p-1)-2*j*((12:ℤ)^q*3^p-1),?_⟩
  rw [outcome,(eval _).tsum_eq]
  push_cast
  rw [← e,← t]
  norm_num [denom,A,B,scaleD]
  ring

theorem comparable : A p q ≤ 4*B p q ∧ B p q ≤ 4*A p q := by
  have e : (3:ℝ)^q = 4^((q:ℝ)*ξ) := by rw [ξ,valid.power]; simp [one_div]
  have p' := abs_lt.mp g.small
  have m : (3:ℝ)^q ≤ 4*4^p := by
    rw [e,← pow_succ',← Real.rpow_natCast 4 (p+1),Nat.cast_add_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have t : (4:ℝ)^p ≤ 4*3^q := by
    rw [e,← Real.rpow_natCast 4 p, mul_comm,← Real.rpow_add_one (by norm_num : (4:ℝ) ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  norm_num [A,B,scaleD]
  rw [show (12:ℝ)=4*3 by norm_num,mul_pow,mul_pow]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ (4:ℝ)^q*3^p by positivity)]
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ (4:ℝ)^q*3^p by positivity)]

theorem distance :
    0 < denom p q * (outcome (idx ξ)-outcome (extIdx ξ p q)) ∧
    denom p q * (outcome (idx ξ)-outcome (extIdx ξ p q)) ≤ 832 * (1/4:ℝ)^J := by
  have u : 1 < A p q := scale_gt (by decide) (by decide) g.hq p
  have v : 1 < B p q := scale_gt (by decide) (by decide) g.hq p
  have d : 0 < denom p q := mul_pos (sub_pos.mpr u) (sub_pos.mpr v)
  refine ⟨mul_pos d (sub_pos.mpr (less g)),?_⟩
  have z : denom p q ≤ A p q * B p q := by unfold denom; nlinarith
  have za : denom p q ≤ 4 * A p q ^ 2 := z.trans (by nlinarith [(comparable g).2])
  have zb : denom p q ≤ 4 * B p q ^ 2 := z.trans (by nlinarith [(comparable g).1])
  let X := (∑' j, part 12 3 (idx ξ) j) - (∑' j, part 12 3 (extIdx ξ p q) j)
  let Y := (∑' j, part 4 12 (idx ξ) j) - (∑' j, part 4 12 (extIdx ξ p q) j)
  have a : denom p q * X ≤ 64*(1/4:ℝ)^J := by
    have t : (A p q)^2 * |X| ≤ _ := error (by decide) (by decide) (by decide) g
    linarith only [t,mul_le_mul_of_nonneg_right za (abs_nonneg X),
      mul_le_mul_of_nonneg_left (le_abs_self X) d.le]
  have b : denom p q * (-Y) ≤ 64*(1/4:ℝ)^J := by
    have t : (B p q)^2 * |Y| ≤ _ := error (by decide) (by decide) (by decide) g
    linarith only [t,mul_le_mul_of_nonneg_right zb (abs_nonneg Y),
      mul_le_mul_of_nonneg_left (neg_le_abs Y) d.le]
  rw [outcome,outcome,(eval _).tsum_eq,(eval _).tsum_eq]
  unfold X at a
  unfold Y at b
  linarith

end SpecialEnd
end FeedbackProof
end
