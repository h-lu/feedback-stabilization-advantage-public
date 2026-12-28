module

public import FeedbackRates.Proofs.KnotLines

/-!
# Strict supporting inequalities and interpolation bounds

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

def bend (a r : ℝ) := if r < 1 ∨ a < r then (1 : ℝ) else -1

variable (h : seriesData a b r s)
include h

theorem bending : StrictMono fun i => bend a r * slope a r s i := by
  intro i j ij
  simp only [bend]
  split
  · simpa using slope_up h (by assumption) ij
  · have e : 1 ≤ r ∧ r < a := by
      have := h.ra
      grind
    simpa using slope_down h e ij

theorem to_right (hx : a ^ (i+1) < x) :
    bend a r * piece a r s i x < bend a r * piece a r s (i+1) x := by
  rw [← sub_pos,← mul_sub,bridge h,← mul_assoc,mul_sub (bend a r)]
  exact mul_pos (sub_pos.mpr (bending h (Nat.lt_succ_self i))) (sub_pos.mpr hx)

theorem to_left (hx : x < a ^ (i+1)) :
    bend a r * piece a r s (i+1) x < bend a r * piece a r s i x := by
  rw [← sub_neg,← mul_sub,bridge h,← mul_assoc,mul_sub (bend a r)]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (bending h (Nat.lt_succ_self i))) (sub_neg.mpr hx)

theorem maximum (hx : a ^ n ≤ x) (hy : x < a ^ (n+1)) (i : ℕ) :
    bend a r * piece a r s i x ≤ bend a r * piece a r s n x := by
  rcases le_total i n with l|l
  · clear hy
    induction n, l using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      have f : a ^ n ≤ x := (pow_le_pow_right₀ h.a1.le (Nat.le_succ n)).trans hx
      have e : bend a r * piece a r s n x ≤ bend a r * piece a r s (n+1) x := by
        rcases hx.eq_or_lt with e|e
        · rw [← e,right h,left]
        exact (to_right h e).le
      exact (ih f).trans e
  induction i, l using Nat.le_induction with
  | base => exact le_rfl
  | succ i l ih =>
    exact (to_left h (hy.trans_le (pow_le_pow_right₀ h.a1.le (Nat.add_le_add_right l 1)))).le.trans ih

theorem support (n i : ℕ) :
    bend a r * piece a r s i (a ^ n) ≤ bend a r * knot r s n := by
  have e := maximum h (n := n) le_rfl (pow_lt_pow_right₀ h.a1 (Nat.lt_succ_self _)) i
  rwa [left] at e

theorem maximum_knot (j i : ℕ) :
    bend a r * piece a r s i ((b ^ j)⁻¹) ≤ bend a r * atKnot a b r s j := by
  rw [at_piece h]
  exact maximum h (h.window j).1 (h.window j).2 _

theorem convex_comb (j : ℕ) :
    let n := ⌊(j:ℝ) * nu a b⌋₊
    ∃ t ∈ Icc (0:ℝ) 1, atKnot a b r s j = (1-t)*knot r s n + t*knot r s (n+1) := by
  intro n
  let z := (b^j)⁻¹
  have g := sub_pos.mpr (pow_lt_pow_right₀ h.a1 (Nat.lt_succ_self n))
  refine ⟨(z-a^n)/(a^(n+1)-a^n),⟨div_nonneg (sub_nonneg.mpr (h.window j).1) g.le,
    (div_le_one g).mpr (sub_le_sub_right (h.window j).2.le _)⟩,?_⟩
  rw [at_piece h,← right h n]
  change piece a r s n z = _
  unfold piece
  field_simp
  ring

theorem value_bounds (j : ℕ)
    (lo : ∀ i : ℕ, |(i:ℝ)-j*nu a b| ≤ 1 → x ≤ knot r s i)
    (hi : ∀ i : ℕ, |(i:ℝ)-j*nu a b| ≤ 1 → knot r s i ≤ y) :
    x ≤ atKnot a b r s j ∧ atKnot a b r s j ≤ y := by
  have v := Nat.floor_le (mul_nonneg (Nat.cast_nonneg j) h.freq.le)
  have w := Nat.lt_floor_add_one ((j:ℝ)*nu a b)
  let n := ⌊(j:ℝ) * nu a b⌋₊
  have i : |(n:ℝ)-j*nu a b| ≤ 1 := by unfold n; rw [abs_le]; constructor <;> linarith
  have k : |((n+1:ℕ):ℝ)-j*nu a b| ≤ 1 := by
    unfold n; rw [abs_le,Nat.cast_add_one]; constructor <;> linarith
  obtain ⟨t,⟨l,u⟩,e⟩ := convex_comb h j
  rw [e]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (lo _ i) (sub_nonneg.mpr u),
      mul_le_mul_of_nonneg_left (lo _ k) l]
  linarith only [mul_le_mul_of_nonneg_left (hi _ i) (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left (hi _ k) l]

end Mech
end FeedbackProof
end
