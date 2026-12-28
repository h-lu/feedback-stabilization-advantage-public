module

public import FeedbackRates.Proofs.Meeting

/-!
# Balance law for the two diagonal entries and existence of dominant products

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

theorem multiplicity (h : upper A) (a b : Fin d) (w : Word 2) (n : ℕ) :
    D A a b (repeatWord w n) = (D A a b w)^n ∧
    ratio A a b (repeatWord w n) = (ratio A a b w)^n ∧
    factor A b (repeatWord w n) = (factor A b w)^n := by
  induction n with
  | zero => simp [repeatWord,ratio,factor]
  | succ n ih =>
    unfold repeatWord at *
    rw [List.replicate_succ,List.flatten_cons,append h,ratio_append h,factor_append h,
      ih.1,ih.2.1,ih.2.2,pow_succ,pow_succ,pow_succ]
    exact ⟨rfl,rfl,rfl⟩

theorem duplicate (h : upper A) (g : dominant A a b w) : dominant A a b (w ++ w) := by
  intro j na nb
  simp only [prod_append,diagonal_mul (triangular_prod h w) (triangular_prod h w),
    abs_pow,lt_min_iff,← sq]
  obtain ⟨x,y⟩ := lt_min_iff.mp (g _ na nb)
  exact ⟨pow_lt_pow_left₀ x (abs_nonneg _) (by decide),
    pow_lt_pow_left₀ y (abs_nonneg _) (by decide)⟩

theorem abs_ratio (r : regular A) (h : upper A) (a b : Fin d) (nw : w ≠ []) :
    |ratio A a b w| = exp ((line A a (frequency w) - line A b (frequency w))*w.length) := by
  rw [ratio,abs_div,two_exp r h nw,two_exp r h nw,sub_mul,Real.exp_sub]

def exponent (A : Family 2 d) (a b : Fin d) := slope A b / (slope A a - slope A b)

namespace Meet
variable (c : Meet A a b p)
include c

theorem existence : ∃ X Y l x, signData A a b X Y l x := by
  obtain ⟨w,nw,dx,hi⟩ := c.dense_side (sub_ne_zero.mpr c.slopes)
  obtain ⟨v,nv,dy,lo⟩ := c.dense_side (sub_ne_zero.mpr c.slopes.symm)
  have x : 1 < |ratio A a b w| := by
    rw [abs_ratio c.reg c.tri _ _ nw,c.compare,Real.one_lt_exp_iff]
    exact mul_pos hi (Plane.length_pos nw)
  have y : |ratio A a b v| < 1 := by
    rw [abs_ratio c.reg c.tri _ _ nv,c.compare,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith) (Plane.length_pos nv)
  refine ⟨w++w,v++v,make c.reg c.tri c.lt (duplicate c.tri dx) (duplicate c.tri dy) ?_ ?_ ?_⟩
  · rw [ratio_append c.tri,← sq,← sq_abs]
    exact one_lt_pow₀ x (by decide)
  · rw [ratio_append c.tri,← sq]
    exact sq_pos_of_ne_zero (ratio_ne c.reg c.tri _ _ _)
  rw [ratio_append c.tri,← sq,← sq_abs]
  exact pow_lt_one₀ (abs_nonneg _) y (by decide)

theorem range : -1 < exponent A a b ∧ exponent A a b < 0 := by
  unfold exponent
  rcases c.opp with ⟨x,y⟩|⟨x,y⟩
  · have z : 0 < slope A a - slope A b := by linarith
    exact ⟨(lt_div_iff₀ z).mpr (by linarith),div_neg_of_neg_of_pos y z⟩
  have z : slope A a - slope A b < 0 := by linarith
  exact ⟨(lt_div_iff_of_neg z).mpr (by linarith),div_neg_of_pos_of_neg y z⟩

theorem balance [NeZero d] (w : Word 2) :
    factor A b w = exp (exponent A a b * log |ratio A a b w|) := by
  by_cases nw : w = []
  · simp [nw,factor,ratio]
  rw [factor,abs_ratio c.reg c.tri _ _ nw,Real.log_exp,two_exp c.reg c.tri nw,
    ← Real.exp_log (Plane.regular_L c.reg),← Real.exp_nat_mul,← Real.exp_sub,← logL c.reg c.tri c.opt,
    c.compare,increment A b (frequency w) p,c.at_b]
  unfold exponent
  have n := sub_ne_zero.mpr c.slopes
  congr 1
  field_simp
  ring

theorem balance_a [NeZero d] (w : Word 2) :
    factor A b w * |ratio A a b w| = exp ((exponent A a b + 1) * log |ratio A a b w|) := by
  rw [c.balance,add_mul,one_mul,Real.exp_add,Real.exp_log (abs_pos.mpr (ratio_ne c.reg c.tri _ _ _))]

theorem large [NeZero d] (w : Word 2) :
    1 ≤ factor A b w ∨ 1 ≤ factor A b w * |ratio A a b w| := by
  rw [c.balance_a,c.balance,Real.one_le_exp_iff,Real.one_le_exp_iff]
  rcases le_total (log |ratio A a b w|) 0 with z|z
  · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos c.range.2.le z)
  exact Or.inr (mul_nonneg (by linarith [c.range.1]) z)

theorem down [NeZero d] (h : 1 < ratio A a b X) : factor A b X < 1 := by
  rw [c.balance,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos c.range.2 (Real.log_pos (h.trans_le (le_abs_self _)))

theorem up [NeZero d] (py : 0 < ratio A a b Y) (hy : ratio A a b Y < 1) :
    factor A b Y * ratio A a b Y < 1 := by
  have b := c.balance_a Y
  rw [abs_of_pos py] at b
  rw [b,Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (by linarith [c.range.1]) (Real.log_neg py hy)

end Meet

end Couple
end FeedbackProof
end
