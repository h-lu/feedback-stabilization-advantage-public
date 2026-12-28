module

public import FeedbackRates.Proofs.SixGapVanishing

/-!
# A cardinality bound for rational torus points near a line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

variable {δ : ι → ℝ} {c : Index D → ℝ}
variable (S : Samples s t D δ α H)
include S

theorem transfer (sc : ∀ i, |c i| ≤ exp H) (z : ∀ i, Zval (c i))
    (h : ∀ i j, |jet Finset.univ (frequency α) c 0 (s i+s j)| ≤ exp (-(16*H))) :
    doubleZero s t (poly c) := by
  intro i j
  by_contra r
  have p := mul_pos (S.pos i) (S.pos j)
  have a := integral_lower r p (clear_sum S z i j)
  have b := (abs_add_le _ _).trans (add_le_add (small_error S sc i j) (h i j))
  rw [sub_add_cancel] at b
  have l := a.trans (mul_le_mul (pair_cost S i j) b (abs_nonneg _)
    (by positivity))
  rw [mul_add,← Real.exp_add,← Real.exp_add] at l
  have k := Real.exp_le_exp.mpr (show H+ -(24*H) ≤ -(15*H) by linarith [S.good])
  rw [show H+ -(16*H) = -(15*H) by ring] at l
  have m : 2*exp (-(15*H)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [S.good, Real.add_one_le_exp (15*H)]
  linarith

theorem witness :
    ∃ p : Ring2, p ∈ Box D ∧ p ≠ 0 ∧ doubleZero s t p := by
  let m := ⌈19*H⌉₊
  have n : (Fintype.card (Index D) : ℝ) ≤ exp H := by
    rw [card_index,Nat.cast_pow]
    exact S.count
  have a : 24*m*1 < Fintype.card (Index D) := by
    have t : (m:ℝ) < 19*H+1 := Nat.ceil_lt_add_one (by linarith [S.good])
    rw [card_index]
    exact_mod_cast (show (24:ℝ)*m*1 < (D:ℝ)^2 by linarith [S.enough])
  have p : 0 < (D:ℝ) * (1+|α|) :=
    mul_pos (zero_lt_one.trans_le S.positive) (by positivity)
  obtain ⟨c,e,z,h,k⟩ := small S.good n (by norm_num) a (frequency α) p (height_freq α)
  simp only [Nat.cast_one,one_mul] at k
  refine ⟨_,poly_box c,poly_ne e,transfer S h z (fun i j => ?_)⟩
  simpa using (vanish_bound n p (height_freq α) h k (S.range i j) (l:=0)
    (by simpa [m] using Nat.le_ceil (19*H)))

theorem count [Fintype ι] : Fintype.card ι ≤ 2*D*D := by
  rcases le_or_gt (Fintype.card ι) (2*D) with l|l
  · refine l.trans (Nat.le_mul_of_pos_right _ ?_)
    exact_mod_cast (show (1:ℝ) ≤ D from S.positive)
  obtain ⟨p,b,n,k⟩ := witness S
  exact zeros S.injective S.origin (apart_all S) b n k l

end Torus.SixGap
end FeedbackProof
end
