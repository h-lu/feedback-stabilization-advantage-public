module

public import FeedbackRates.Proofs.CarryPolynomial

/-!
# Growth away from the interpolation interval

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Window
variable {X : Type}

open Estimate
variable {C : ℝ}

theorem abs_choose (s : ℤ) (k : ℕ) : (Ring.choose s k).natAbs ≤ 2^(s.natAbs+k) := by
  rcases le_total 0 s with h|h
  · have e : Ring.choose s k = (s.natAbs.choose k:ℤ) := by
      rw [← Ring.choose_natCast,Int.natAbs_of_nonneg h]
    rw [e,Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  cases k with
  | zero => simp [Nat.one_le_pow]
  | succ k =>
    have e : Ring.choose s (k+1) =
        Int.negOnePow (k+1:ℕ) • (Nat.choose (s.natAbs+k) (k+1) : ℤ) := by
      rw [← Ring.choose_natCast,Nat.cast_add s.natAbs k,show (s.natAbs:ℤ)+k =
        (s.natAbs:ℤ)+↑(k+1:ℕ)-1 by omega,← Ring.choose_neg,
        ← Int.eq_neg_natAbs_of_nonpos h]
    rw [e]
    have v := Nat.choose_le_two_pow (s.natAbs+k) (k+1)
    have w (a : ℤˣ) (n : ℕ) : (a • (n:ℤ)).natAbs = n := by
      rcases Int.units_eq_one_or a with e'|e' <;> simp [e']
    rw [w]
    exact v.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem norm_choose (s : ℤ) (k : ℕ) :
    ‖(↑(Ring.choose s k : ℤ) : ℂ)‖ ≤ exp ((s.natAbs:ℝ) + k) := by
  have c : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have e : (↑(Ring.choose s k).natAbs:ℝ) ≤ 2^(s.natAbs+k) := by exact_mod_cast abs_choose s k
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  refine e.trans ?_
  simpa only [← Real.exp_nat_mul,Nat.cast_add,mul_one] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) c (s.natAbs+k)

theorem partial_growth (g : G) (h : 0 ≤ C) (e : ‖included g (z-1)‖ ≤ exp C)
    (s : ℤ) (d : ℕ) :
    ‖included g (partialSum z d s)‖ ≤ exp (s.natAbs + d*(2+C)) := by
  rw [partialSum,map_sum]
  have w : ∀ k ∈ Finset.range (d+1),
      ‖included g ((↑(Ring.choose s k : ℤ):A) * (z-1)^k)‖ ≤
        exp (s.natAbs + d*(1+C)) := by
    intro k p
    rw [map_mul,map_pow,map_intCast,norm_mul,norm_pow]
    refine (mul_le_mul (norm_choose _ _) (pow_le_pow_left₀ (norm_nonneg _) e k)
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    have l : (k:ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp p)
    nlinarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ w).trans ?_)
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    show (s.natAbs:ℝ)+d*(2+C)=d+(s.natAbs+d*(1+C)) by ring,Real.exp_add (d:ℝ)]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le

theorem growth (g : G) (h : 0 ≤ C) (e : ‖included g (z-1)‖ ≤ exp C)
    (v : ‖included g z⁻¹‖ ≤ exp C) (s : ℤ) (D : ℕ) :
    ‖included g (interpolate z D s)‖ ≤ exp (s.natAbs + D*(5+3*C)) := by
  rw [interpolate,map_mul,map_pow,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) v D)
    (partial_growth g h e (s+D) (2*D)) (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have p : (↑(s+D).natAbs:ℝ) ≤ s.natAbs + D := by
    exact_mod_cast (Int.natAbs_add_le s D).trans (by simp)
  push_cast
  linarith

end Window

end Kummer
end FeedbackProof
end
