module

public import FeedbackRates.Proofs.KnotSupports
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A common summable bound and the value of the majorant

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

def cost (a b r s : ℝ) := (r + 1/r + nu a b + 1) / s

def major (C R : ℝ) (j : ℕ) : ℝ := C * ((j:ℝ)+1) * R ^ j

theorem major_sum {C R : ℝ} (p : 0 < R) (b : R < 1) :
    HasSum (major C R) (C * (R / (1-R)^2 + 1/(1-R))) := by
  have t := hasSum_coe_mul_geometric_of_norm_lt_one (r := R)
    (by rwa [Real.norm_eq_abs,abs_of_pos p])
  have q := t.add (hasSum_geometric_of_lt_one p.le b)
  rw [one_div]
  apply (q.mul_left C).congr_fun
  intro i
  simp only [major]
  ring

variable (h : seriesData a b r s)
include h

theorem cost_pos : 0 < cost a b r s := by
  have := h.pr
  have := h.freq
  have := h.ps
  unfold cost
  positivity

theorem knot_growth (w : |(i:ℝ)-(j:ℝ)*nu a b| ≤ 1) :
    knot r s i ≤ (r + 1/r + nu a b + 1) * j * (r ^ nu a b) ^ j ∨ j = 0 := by
  by_cases e : j = 0
  · exact Or.inr e
  left
  have l : (1:ℝ) ≤ j := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero e)
  have p := h.pr
  have p' := one_div_pos.mpr p
  have t := h.freq
  rw [abs_le] at w
  unfold knot
  split
  · subst r
    rw [Real.one_rpow,one_pow,mul_one]
    have := h.ps
    norm_num
    nlinarith [mul_nonneg this.le (Nat.cast_nonneg (α := ℝ) i)]
  have y : r + 1/r ≤ (r + 1/r + nu a b + 1) * j :=
    (show r + 1/r ≤ r + 1/r + nu a b + 1 by linarith).trans
      (le_mul_of_one_le_right (by positivity) l)
  apply le_trans _ (mul_le_mul_of_nonneg_right y (by positivity))
  rw [← Real.rpow_mul_natCast p.le,← Real.rpow_natCast r i]
  rcases le_total r 1 with k|k
  · have g := Real.rpow_le_rpow_of_exponent_ge p k
      (show nu a b * j - 1 ≤ (i:ℝ) by linarith)
    rw [Real.rpow_sub_one p.ne'] at g
    have : 0 < r ^ (nu a b * j) := by positivity
    apply g.trans
    rw [add_mul,one_div,div_eq_inv_mul]
    exact le_add_of_nonneg_left (by positivity)
  have g := Real.rpow_le_rpow_of_exponent_le k (show (i:ℝ) ≤ nu a b * j + 1 by linarith)
  rw [Real.rpow_add_one p.ne'] at g
  apply g.trans
  rw [mul_comm,add_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem term (j i : ℕ) (w : |(i:ℝ)-((j+1:ℕ):ℝ)*nu a b| ≤ 1) :
    s ^ j * knot r s i ≤ major (cost a b r s) (s * r ^ nu a b) j := by
  have k := (knot_growth h w).resolve_right (Nat.succ_ne_zero _)
  have ps := h.ps
  have g := mul_le_mul_of_nonneg_left k (pow_pos ps j).le
  have e : s^j*( (r + 1/r + nu a b + 1) * ((j+1:ℕ):ℝ) * (r ^ nu a b) ^ (j+1)) =
      major (cost a b r s) (s * r ^ nu a b) j * (s * r ^ nu a b) := by
    rw [major,cost,mul_pow,Nat.cast_add_one,pow_succ]
    field_simp
  apply g.trans
  rw [e]
  have := cost_pos h
  have := h.prod_pos
  exact mul_le_of_le_one_right (by unfold major; positivity) h.decay.le

theorem bounds (j : ℕ) : 0 ≤ summand a b r s j ∧
    summand a b r s j ≤ major (cost a b r s) (s * r ^ nu a b) j := by
  have y := pow_pos h.ps j
  have e := value_bounds h (j+1) (fun n _ => h.knot_nn n)
    (y := major (cost a b r s) (s * r ^ nu a b) j / s^j)
    (fun i w => (le_div_iff₀' y).mpr (term h j i w))
  exact ⟨mul_nonneg y.le e.1,(le_div_iff₀' y).mp e.2⟩

theorem summable : Summable (summand a b r s) :=
  Summable.of_nonneg_of_le (fun n => (bounds h n).1) (fun n => (bounds h n).2)
    (major_sum h.prod_pos h.decay).summable

theorem nn : 0 ≤ star a b r s := tsum_nonneg fun n => (bounds h n).1

end Mech
end FeedbackProof
end
