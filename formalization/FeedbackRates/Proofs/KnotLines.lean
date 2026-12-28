module

public import FeedbackRates.Proofs.Model

/-!
# Supporting lines of the interpolation on geometric knots

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace seriesData
open Real (log exp)
variable {a b r s c d' u v x y z : ℝ} {i j l n p q : ℕ}

variable (h : seriesData a b r s)
include h

theorem a1 : 1 < a := h.1
theorem pa : 0 < a := zero_lt_one.trans h.1
theorem pb : 0 < b := h.2.1
theorem b1 : b < 1 := h.2.2.1
theorem pr : 0 < r := h.2.2.2.1
theorem ps : 0 < s := h.2.2.2.2.1
theorem ra : r ≠ a := h.2.2.2.2.2.1
theorem decay : s * r ^ nu a b < 1 := h.2.2.2.2.2.2

theorem prod_pos : 0 < s * r ^ nu a b := mul_pos h.ps (Real.rpow_pos_of_pos h.pr _)

theorem small (e : 1 ≤ r) : s < 1 :=
  (le_mul_of_one_le_right h.ps.le
    (Real.one_le_rpow e (div_nonneg (Real.log_pos ((one_lt_div h.pb).2 h.b1)).le
      (Real.log_pos h.a1).le))).trans_lt h.decay

theorem freq : 0 < nu a b := div_pos (Real.log_pos ((one_lt_div h.pb).2 h.b1))
  (Real.log_pos h.a1)

theorem ratio : a ^ nu a b = b⁻¹ := by
  rw [Real.rpow_def_of_pos h.pa,nu,mul_div_cancel₀ _ (Real.log_pos h.a1).ne',
    Real.exp_log (one_div_pos.mpr h.pb),one_div]

theorem power (j : ℕ) : a ^ ((j:ℝ)*nu a b) = (b ^ j)⁻¹ := by
  rw [mul_comm,Real.rpow_mul_natCast h.pa.le,h.ratio,inv_pow]

theorem window (j : ℕ) :
    let n := ⌊(j:ℝ) * nu a b⌋₊
    a ^ n ≤ (b ^ j)⁻¹ ∧ (b ^ j)⁻¹ < a ^ (n+1) := by
  intro n
  rw [← h.power,← Real.rpow_natCast,← Real.rpow_natCast a (n+1),Nat.cast_add_one]
  exact ⟨Real.rpow_le_rpow_of_exponent_le h.a1.le
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) h.freq.le)),
    Real.rpow_lt_rpow_of_exponent_lt h.a1 (Nat.lt_floor_add_one _)⟩

theorem knot_nn (n : ℕ) : 0 ≤ knot r s n := by
  unfold knot
  split
  · exact mul_nonneg (sub_nonneg.mpr (h.small (by order)).le) (Nat.cast_nonneg _)
  exact pow_nonneg h.pr.le _

end seriesData

namespace Mech
variable {a b r s : ℝ}

def slope (a r s : ℝ) (n : ℕ) : ℝ := (knot r s (n+1) - knot r s n) / (a-1) / a ^ n

def piece (a r s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  knot r s n + slope a r s n * (x - a ^ n)

theorem left (a r s : ℝ) (n : ℕ) : piece a r s n (a ^ n) = knot r s n := by simp [piece]

variable (h : seriesData a b r s)
include h

theorem right (n : ℕ) : piece a r s n (a ^ (n+1)) = knot r s (n+1) := by
  have := h.pa
  have e := sub_pos.mpr h.a1
  rw [piece,slope,pow_succ]
  field_simp
  ring

theorem at_piece (j : ℕ) :
    atKnot a b r s j = piece a r s ⌊(j:ℝ) * nu a b⌋₊ ((b ^ j)⁻¹) := by
  have := h.pa
  simp only [atKnot,piece,slope]
  congr 1
  field_simp

theorem bridge (n : ℕ) (x : ℝ) :
    piece a r s (n+1) x - piece a r s n x =
      (slope a r s (n+1) - slope a r s n)*(x - a ^ (n+1)) := by
  have e := right h n
  unfold piece at *
  linarith only [e]

theorem next (n : ℕ) : slope a r s (n+1) = r/a * slope a r s n := by
  have := h.pa
  simp only [slope,knot,pow_succ,Nat.cast_add_one]
  split
  · subst r
    ring
  ring

theorem slope_pos (e : 1 ≤ r) (n : ℕ) : 0 < slope a r s n := by
  have p : 0 < knot r s (n+1) - knot r s n := by
    simp only [knot,pow_succ,Nat.cast_add_one]
    split
    · linarith [h.small e]
    exact sub_pos.mpr (lt_mul_of_one_lt_right (pow_pos h.pr _) (lt_of_le_of_ne e (Ne.symm ‹r ≠ 1›)))
  exact div_pos (div_pos p (sub_pos.mpr h.a1)) (pow_pos h.pa _)

theorem slope_neg (e : r < 1) (n : ℕ) : slope a r s n < 0 := by
  have p : knot r s (n+1) - knot r s n < 0 := by
    simp only [knot,ite_eq_right e.ne,pow_succ]
    exact sub_neg.mpr (mul_lt_of_lt_one_right (pow_pos h.pr _) e)
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos p (sub_pos.mpr h.a1)) (pow_pos h.pa _)

theorem slope_up (e : r < 1 ∨ a < r) : StrictMono (slope a r s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [next h]
  rcases e with e|e
  · simpa only [one_mul] using mul_lt_mul_of_neg_right
      ((div_lt_one h.pa).mpr (e.trans h.a1)) (slope_neg h e n)
  exact lt_mul_of_one_lt_left (slope_pos h (h.a1.trans e).le _) ((one_lt_div h.pa).mpr e)

theorem slope_down (e : 1 ≤ r ∧ r < a) : StrictAnti (slope a r s) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [next h]
  exact mul_lt_of_lt_one_left (slope_pos h e.1 _) ((div_lt_one h.pa).mpr e.2)

end Mech
end FeedbackProof
end
