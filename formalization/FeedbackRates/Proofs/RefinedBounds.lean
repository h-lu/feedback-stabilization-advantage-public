module

public import FeedbackRates.Proofs.RefinedScales

/-!
# Selection on any support exceeding three quarters of the grid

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

theorem ratio_balance (s : T = ratio C*n) :
    4*(24*(32*C*n*((32*C*T)*(32*C*T*(32*C*T))))*(8192*digits C)) = 3*T^4 := by
  rw [s]
  unfold ratio
  ring

theorem left_small (h : 0 < C) (s : T = ratio C*n) : n ≤ T := by
  rw [s]
  exact Nat.le_mul_of_pos_left _ (ratio_pos h)

theorem price (h : 0 < C) (s : T = ratio C*n) :
    5*(T:ℝ)+(((32*C*T:ℕ):ℝ)+(↑(32*C*n:ℕ):ℝ))*(2*log ((ratio C:ℝ)+1)+8)
      ≤ (↑(8192*digits C:ℕ):ℝ)*((C:ℝ)*T) := by
  have a : 1 ≤ (C:ℝ) := by exact_mod_cast h
  have b : (n:ℝ) ≤ T := Nat.cast_le.mpr (left_small h s)
  have d := digits_one C
  have x : 32*(C:ℝ)*T+32*C*n ≤ 64*C*T := by
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) C)]
  have y := mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ 120*(digits C:ℝ))
  have u := mul_le_mul_of_nonneg_left (ratio_bound h)
    (by positivity : 0 ≤ 32*(C:ℝ)*T+32*C*n)
  have v := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le d a)
    (Nat.cast_nonneg (α:=ℝ) T)
  push_cast
  linarith only [y,u,v]

theorem pick (h : 8 ≤ C) (z : 0 < n) (s : T = ratio C*n)
    (b : ∀ i, box T (w i)) (r : 3*T^4 < 4*Fintype.card ι)
    (m : Fintype.card ι ≤ T^4) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ (∀ i, |(a i:ℝ)| ≤ exp ((C:ℝ)*T)) ∧
      below w (fun i => (a i:ℝ)) (ratio C) (32*C*T) := by
  have c : 0 < C := by omega
  have g := ratio_pos c
  have p : 0 < T := by rw [s]; positivity
  have i : 1 ≤ (C:ℝ)*T := by exact_mod_cast Nat.mul_pos c p
  have d := digits_positive C
  have v : (Fintype.card ι:ℝ) ≤ exp ((C:ℝ)*T) := by
    apply le_trans _ ((volume T).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 ≤ C)) (by positivity))))
    exact Nat.cast_le.mpr (m.trans_eq (count T).symm)
  obtain ⟨a,u,y,f⟩ := choose_arrays b i v (show 1 ≤ 8192*digits C by omega)
    (L:=32*C*T) (R:=32*C*n) (by have l := ratio_balance s; omega) (price c s)
  exact ⟨a,u,y,exact_region g b f le_rfl (by rw [s]; exact le_of_eq (by ring))⟩
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
