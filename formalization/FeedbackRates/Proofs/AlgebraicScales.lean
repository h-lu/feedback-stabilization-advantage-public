module

public import FeedbackRates.Proofs.IntegerJet
public import FeedbackRates.Proofs.ExpGrid

/-!
# Simultaneous scales for derivatives, denominator height and degree

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

structure Scales (d A U : ℝ) (D N : ℕ) (H : ℝ) : Prop where
  big : 1 ≤ (N:ℝ)
  height : 1 ≤ H
  count : (N:ℝ)^8 ≤ exp H
  den : d^((N^4)*(N^2)) ≤ exp H
  length : exp 1 * (A*(N:ℝ)^4) * (U*(N:ℝ)^2) ≤ H
  power : ∀ l ≤ N^6, (A * (N:ℝ)^4)^l ≤ exp H
  room : 24 * (19*(D*H) + ((N^6:ℕ):ℝ) + 1)*D < (N:ℝ)^8

theorem scales {d A U : ℝ} (dp : 0 < d) (ap : 0 < A) (up : 0 < U) (D : ℕ) :
    ∃ N H, Scales d A U D N H := by
  let C := 8 + |log d| + |log A| + exp 1 * A * U
  obtain ⟨N,n⟩ := exists_nat_gt (24*(19*(D*C)+2)*D + 1)
  have c : 0 < exp 1 * A * U := by positivity
  have b : 8 ≤ C := by unfold C; linarith [abs_nonneg (log d),abs_nonneg (log A)]
  have b' : 1 ≤ (N:ℝ) :=
    le_trans (le_add_of_nonneg_left (by unfold C; positivity)) n.le
  have p : 0 < (N:ℝ) := zero_lt_one.trans_le b'
  have v : (1:ℝ) ≤ (N:ℝ)^7 := one_le_pow₀ b'
  have w : (N:ℝ) ≤ (N:ℝ)^7 := by simpa using pow_le_pow_right₀ b' (by decide : 1 ≤ (7:ℕ))
  have z : (N:ℝ)^6 ≤ (N:ℝ)^7 := pow_le_pow_right₀ b' (by decide)
  have g := Real.log_le_sub_one_of_pos p
  refine ⟨N,C*N^7,b',by nlinarith,?_,?_,?_,?_,?_⟩
  · rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    push_cast
    nlinarith
  · rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,← pow_add]
    push_cast
    change (N:ℝ)^6 * log d ≤ _
    have l : log d ≤ C := by unfold C; linarith [le_abs_self (log d),abs_nonneg (log A)]
    calc
      _ ≤ (N:ℝ)^6 * C := mul_le_mul_of_nonneg_left l (by positivity)
      _ ≤ _ := by nlinarith
  · have l : exp 1 * A * U ≤ C := by unfold C; linarith [abs_nonneg (log d),abs_nonneg (log A)]
    calc
      _ = (exp 1*A*U)*(N:ℝ)^6 := by ring
      _ ≤ _ := mul_le_mul l z (by positivity) (by linarith)
  · intro l h
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Real.log_mul ap.ne' (by positivity),
      Real.log_pow]
    push_cast
    have r : (l:ℝ) ≤ (N:ℝ)^6 := by exact_mod_cast h
    have t : log A + 4*log N ≤ C*N := by
      have s : log A + 8 ≤ C := by unfold C; linarith [le_abs_self (log A),abs_nonneg (log d)]
      nlinarith
    calc
      _ ≤ (l:ℝ) * (C*N) := mul_le_mul_of_nonneg_left t (by positivity)
      _ ≤ (N:ℝ)^6 * (C*N) := mul_le_mul_of_nonneg_right r (by unfold C; positivity)
      _ = _ := by ring
  push_cast
  apply lt_of_le_of_lt (b := 24*(19*(D*C)+2)*D*(N:ℝ)^7)
  · have e : (0:ℝ) ≤ D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add z v) e]
  rw [show (N:ℝ)^8 = (N:ℝ)*(N:ℝ)^7 by ring]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

end LogMatrix
end FeedbackProof
end
