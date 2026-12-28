module

public import FeedbackRates.Proofs.RefinedSelection

/-!
# An integral fourth-power scale with one binary digit factor

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

namespace Refined
open Real (sqrt)
variable {C : ℕ}

def digits (a : ℕ) := Nat.log 2 a + 1

def ratio (C : ℕ) := 2^38 * digits C * C^4

theorem digits_positive (a : ℕ) : 0 < digits a := Nat.succ_pos _

theorem digits_one (a : ℕ) : 1 ≤ (digits a:ℝ) := by exact_mod_cast digits_positive a

theorem log_digits (a : ℕ) : log (a:ℝ) ≤ digits a := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp
  have q : (a:ℝ) ≤ 2^digits a := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le
  rw [← mul_one ((digits a:ℕ):ℝ)]
  apply (Real.log_le_log (by positivity) q).trans
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by norm_num :
    (0:ℝ) < 2)]) (by positivity)

theorem ratio_pos (h : 0 < C) : 0 < ratio C :=
  Nat.mul_pos (Nat.mul_pos (by decide) (digits_positive _)) (by positivity)

theorem ratio_bound (h : 0 < C) :
    2*log ((ratio C:ℝ)+1)+8 ≤ 120*digits C := by
  have d := digits_one C
  have r : 1 ≤ (ratio C:ℝ) := by exact_mod_cast ratio_pos h
  have a := Real.log_le_log (by linarith : 0 < (ratio C:ℝ)+1)
    (by linarith : (ratio C:ℝ)+1 ≤ 2*ratio C)
  have p : 0 < (digits C:ℝ) := by linarith
  have b : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have e : log (2*(ratio C:ℝ)) = log 2+38*log 2+log (digits C)+4*log C := by
    unfold ratio
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    norm_num
    ring
  rw [e] at a
  linarith [Real.log_le_sub_one_of_pos p,log_digits C]

theorem ratio_count (h : 0 < C) (z : 0 < n) (s : T = ratio C*n) :
    24*(32*C*n*((32*C*T)*(32*C*T*(32*C*T))))*(8192*digits C) <
      Fintype.card (Grid T) := by
  have r := ratio_pos h
  have d := digits_positive C
  have q : 24*32^4*8192 * (digits C*C^4) < ratio C := by
    unfold ratio
    rw [mul_assoc (2^38)]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have p : 0 < T := by rw [s]; positivity
  rw [count]
  convert Nat.mul_lt_mul_of_pos_right q (show 0 < n*T^3 by positivity) using 1
  · ring
  rw [← mul_assoc,← s]
  ring
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
