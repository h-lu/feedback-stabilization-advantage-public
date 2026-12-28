module

public import FeedbackRates.Proofs.MaximalRuns

/-!
# Homogenization, integer error bounds and the binary sign test

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Subseq
open List
variable {u v w ξ : Word 2} {a b i j n : ℕ}

open MvPolynomial

variable {z : Fin k → ℕ}

theorem coordinates (h : represented w z) (i : Fin k) :
    2 * (doubled i w : ℝ) = (C k w : ℝ) * z i := by exact_mod_cast h i

theorem evaluate (h : represented w z) (p : MvPolynomial (Fin k) ℤ) :
    homogenized p w = (C k w : ℝ)^(max 1 p.totalDegree) *
      ↑(eval (fun i => (z i : ℤ)) p) := by
  rw [eval_eq']
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t e
  have l := le_totalDegree e
  rw [Finsupp.sum_fintype t (fun _ e => e) (fun _ => rfl)] at l
  have b : (∑ i, t i) ≤ max 1 p.totalDegree := l.trans (le_max_right _ _)
  simp only [coordinates h,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  unfold C
  rw [← mul_assoc, mul_assoc _ ((_ : ℝ) ^ _) (_ ^ _),← pow_add,Nat.sub_add_cancel b]
  ring

def error (p : MvPolynomial (Fin k) ℤ) (w : Word 2) :=
  homogenized p w ^ 2 + (C k w : ℝ)^2 * (C (k+1) w : ℝ)^2

theorem error_zero (h : represented w z) {p : MvPolynomial (Fin k) ℤ}
    (s : clear k w) (e : eval (fun i => (z i : ℤ)) p = 0) :
    error p w = 0 := by simp [error,evaluate h,e,no_more s]

theorem unit_square {n : ℤ} (h : n ≠ 0) : 1 ≤ (n:ℝ)^2 := by
  have b : (1:ℤ) ≤ n^2 := by
    have p := sq_pos_of_ne_zero h
    omega
  exact_mod_cast b

theorem positive_error (p : MvPolynomial (Fin k) ℤ) (b : 0 < C (k+1) w) :
    (C k w : ℝ)^2 ≤ error p w := by
  have t : 1 ≤ (C (k+1) w : ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ C (k+1) w from b))
  exact (le_mul_of_one_le_right (sq_nonneg _) t).trans
    (le_add_of_nonneg_left (sq_nonneg _))

theorem small_error {p : MvPolynomial (Fin k) ℤ} (b : error p w < (C k w : ℝ)^2) :
    0 < C k w ∧ ∃ z, represented w z ∧ eval (fun i => (z i : ℤ)) p = 0 := by
  have u : 0 < C k w := by
    by_contra! t
    simp [error,Nat.eq_zero_of_le_zero t] at b
    exact (sq_nonneg _).not_gt b
  have l := Nat.eq_zero_of_not_pos (fun t => b.not_ge (positive_error p t))
  obtain ⟨x,h⟩ := decode u l
  refine ⟨u,x,h,?_⟩
  by_contra t
  have q : 1 ≤ (C k w : ℝ) := by exact_mod_cast (show 1 ≤ C k w from u)
  have f := pow_le_pow_right₀ q (le_max_left 1 p.totalDegree)
  rw [pow_one] at f
  apply b.not_ge
  rw [error,evaluate h,mul_pow]
  exact (le_mul_of_one_le_right
    (sq_nonneg _) (unit_square t) |>.trans (le_add_of_nonneg_right (by positivity))).trans'
      (pow_le_pow_left₀ (by positivity) f _)

theorem test_error (p : MvPolynomial (Fin (k+1)) ℤ) (e : ℕ) (w : Word 2) :
    wordTest p e w = error p w +
      (2 * (doubled (0:Fin (k+1)) w : ℝ) - e * (C (k+1) w:ℝ))^2 -
      (C (k+1) w : ℝ)^2/2 := by unfold wordTest error C;ring

theorem test_positive (p : MvPolynomial (Fin (k+1)) ℤ) (e : ℕ) :
    ∃ w, 0 < wordTest p e w := by
  obtain ⟨w,u,v⟩ := abundant (k+1)
  refine ⟨w,?_⟩
  rw [test_error]
  have g := positive_error p v
  have t : 0 < (C (k+1) w : ℝ)^2 := by positivity
  nlinarith [sq_nonneg (2 * (doubled (0:Fin (k+1)) w : ℝ) - e * (C (k+1) w:ℝ))]

theorem test_iff (p : MvPolynomial (Fin (k+1)) ℤ) (e : ℕ) :
    (∃ z : Fin (k+1) → ℕ, z 0 = e ∧ eval (fun i => (z i : ℤ)) p = 0) ↔
      ∃ w, wordTest p e w < 0 := by
  constructor
  · rintro ⟨z,r,t⟩
    obtain ⟨w,u,c,h⟩ := encode z
    refine ⟨w,?_⟩
    rw [test_error,error_zero h c t,coordinates h,r,mul_comm _ (e:ℝ),sub_self]
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add,zero_sub,neg_lt_zero]
    positivity
  rintro ⟨w,d⟩
  rw [test_error] at d
  obtain ⟨u,z,h,f⟩ := small_error (p := p) (w := w)
    (by nlinarith [sq_nonneg (C (k+1) w:ℝ),
      sq_nonneg (2 * (doubled (0:Fin (k+1)) w : ℝ) - e * (C (k+1) w:ℝ))])
  refine ⟨z,?_,f⟩
  by_contra b
  have t := unit_square (show (z 0:ℤ) - e ≠ 0 from sub_ne_zero.mpr (by exact_mod_cast b))
  push_cast at t
  rw [coordinates h,mul_comm (e:ℝ),← mul_sub,mul_pow] at d
  have g : 0 ≤ error p w := by unfold error;positivity
  nlinarith [le_mul_of_one_le_right (sq_nonneg (C (k+1) w:ℝ)) t]

end Subseq
end FeedbackProof
end
