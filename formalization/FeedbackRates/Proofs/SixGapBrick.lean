module

public import FeedbackRates.Proofs.SixGapPopulation

/-!
# A nonuniform box with more points than allowed by the square bound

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

variable {A M P : ℕ} {w : ℝ}

def sideFor (M P : ℕ) := 2^36 * M * P

def budget (A M P : ℕ) := 2^38 * A * M * P

def margin (A M P : ℕ) : ℝ :=
  exp (-((2:ℝ)^101 * ((A:ℝ)*M*P)^2))

abbrev Brick (A M P : ℕ) :=
  Fin (sideFor M P) × Fin (sideFor A P) × Fin (sideFor A M)

theorem side_two (m : 0 < M) (p : 0 < P) : 1 < sideFor M P := by
  have h : 2^36 ≤ sideFor M P :=
    (Nat.le_mul_of_pos_right _ m).trans (Nat.le_mul_of_pos_right _ p)
  omega

theorem budget_pos (a : 0 < A) (m : 0 < M) (p : 0 < P) : 1 ≤ budget A M P := by
  unfold budget
  exact Nat.succ_le_of_lt (by positivity)

theorem fit : sideFor M P*A + sideFor A P*M + sideFor A M*P ≤ budget A M P := by
  unfold budget sideFor
  calc
    _ = (3*2^36)*(A*M*P) := by ring
    _ ≤ (2^38)*(A*M*P) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem excess (a : 0 < A) (m : 0 < M) (p : 0 < P) :
    2^29 * (budget A M P)^2 < Fintype.card (Brick A M P) := by
  unfold Brick
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  unfold budget sideFor
  calc
    _ = 2^105 * (A*M*P)^2 := by ring
    _ < 2^108 * (A*M*P)^2 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by ring

theorem margin_eq (A M P : ℕ) :
    margin A M P = radius (budget A M P) ^ 2 := by
  rw [radius, sq, ← Real.exp_add,margin,budget]
  push_cast
  congr 1
  ring

theorem absorb (N : ℕ) : N * (radius N)^2 ≤ radius N := by
  rw [sq,← mul_assoc]
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  rw [radius,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  have h := Real.add_one_le_exp ((2:ℝ)^24*(N:ℝ)^2)
  nlinarith [sq_nonneg ((N:ℝ)-1)]

def atIndex (x y z : ℝ) (i : Brick A M P) : ℝ :=
  (i.1.val:ℝ)*x + i.2.1.val*y + i.2.2.val*z

theorem at_cost (a : cost A x) (b : cost M y) (c : cost P z) (i : Brick A M P) :
    cost (budget A M P) (atIndex x y z i) :=
  (((a.times i.1.val).add (b.times i.2.1.val)).add (c.times i.2.2.val)).weaken
    ((Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right A i.1.isLt.le)
      (Nat.mul_le_mul_right M i.2.1.isLt.le)) (Nat.mul_le_mul_right P i.2.2.isLt.le)).trans fit)

theorem small_indices (a : 0 < A) (b : 0 < M) (c : 0 < P) (i : Brick A M P) :
    i.1.val + i.2.1.val + i.2.2.val ≤ budget A M P := by
  refine le_trans (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) fit
  · exact i.1.isLt.le.trans (Nat.le_mul_of_pos_right _ a)
  · exact i.2.1.isLt.le.trans (Nat.le_mul_of_pos_right _ b)
  exact i.2.2.isLt.le.trans (Nat.le_mul_of_pos_right _ c)

end Torus.SixGap
end FeedbackProof
end
