module

public import FeedbackRates.Proofs.SixGapCost
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform square loss and a finite counting estimate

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


def widthFor (N : ℕ) := 16384 * N
def fuel (N : ℕ) : ℝ := 32 * widthFor N * (N:ℝ)
def radius (N : ℕ) : ℝ := exp (-((2:ℝ)^24*(N:ℝ)^2))

theorem width_pos (h : 1 ≤ N) : 1 ≤ (widthFor N:ℝ) := by
  unfold widthFor
  exact_mod_cast (by omega : 1 ≤ 16384*N)

theorem fuel_large (h : 1 ≤ N) : 32 * N ≤ fuel N := by
  have w := mul_le_mul_of_nonneg_right (width_pos h) (Nat.cast_nonneg (α:=ℝ) N)
  unfold fuel
  linarith

theorem fuel_one (h : 1 ≤ N) : 1 ≤ fuel N := by
  have w : 1 ≤ (N:ℝ) := by exact_mod_cast h
  linarith [fuel_large h]

theorem enough (h : 1 ≤ N) : 24*(19*fuel N+1) < (widthFor N:ℝ)^2 := by
  have w : 1 ≤ (N:ℝ) := by exact_mod_cast h
  unfold fuel widthFor
  push_cast
  nlinarith

theorem many (h : 1 ≤ N) : (widthFor N:ℝ)^2 ≤ exp (fuel N) := by
  have w : 1 ≤ (N:ℝ) := by exact_mod_cast h
  have d := width_pos h
  have v := Real.add_one_le_exp (widthFor N)
  rw [sq]
  refine (mul_self_le_mul_self (by positivity)
    (show (widthFor N:ℝ) ≤ exp (widthFor N) by linarith)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,fuel]
  nlinarith

theorem precision (N : ℕ) : radius N ≤ exp (-(30*fuel N)) := by
  rw [radius,Real.exp_le_exp,fuel,widthFor]
  push_cast
  nlinarith [sq_nonneg (N:ℝ)]

theorem narrow : radius N ≤ 1 :=
  Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))

theorem side (h : 1 ≤ N) (b : cost N x) (c : cost N y)
    (l : |y - α*x| ≤ radius N) : (1+|α|)*|x| ≤ 3*N := by
  have q : 1 ≤ (N:ℝ) := by exact_mod_cast h
  have e := (abs_sub y (y-α*x)).trans (add_le_add c.1 (l.trans narrow))
  rw [sub_sub_cancel,abs_mul] at e
  rw [add_mul,one_mul]
  linarith [b.1]

theorem two_sides (h : 1 ≤ N) (b : (1+|α|)*|x| ≤ 3*N) (c : (1+|α|)*|y| ≤ 3*N) :
    exp 1 * ((widthFor N:ℝ)*(1+|α|)) * |x+y| ≤ fuel N := by
  have e : (1+|α|)*|x+y| ≤ 6*N := by
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 1+|α|)).trans
    rw [mul_add]
    linarith
  have g := mul_le_mul (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (Nat.cast_nonneg (α:=ℝ) (widthFor N))) e (by positivity) (by positivity)
  unfold fuel
  have w := mul_pos (zero_lt_one.trans_le (width_pos h))
    (by exact_mod_cast (show 0 < N from h) : (0:ℝ) < N)
  linarith

end Torus.SixGap
end FeedbackProof
end
