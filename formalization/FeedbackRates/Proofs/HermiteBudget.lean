module

public import FeedbackRates.Proofs.HermiteScales

/-!
# The height window for a fixed jet order

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}
variable {u v : Fin 2 → ℝ} {δ A U : ℝ}
variable {M Y V : ℝ} (h : Input f D u v z δ A H)

theorem short_charge (x M H : ℝ) (d : ℕ) (a : 1 ≤ A) :
    ∀ᶠ N : ℕ in atTop, charge x (2*(A*N^2)+M*(N+H+1)) d + 1 ≤ 3*A*N^2 := by
  filter_upwards [eventually_room M (M*(H+1)+d*(3+|x|)+1)] with N w
  unfold charge
  linarith only [w,le_mul_of_one_le_left (sq_nonneg (N:ℝ)) a]

theorem small_score (J r d : ℕ) (a : 1 ≤ A) (k : 4*A ≤ n) :
    ∀ᶠ N : ℕ in atTop, score (3*A*N^2) ((N*N*J)*(r+1)) ≤ (d:ℝ)+(↑(n*N*N:ℕ):ℝ) := by
  let C := 2*((J:ℝ)*(r+1)+1)
  have c : 0 < C := by unfold C; positivity
  filter_upwards [eventually_room 2 (1+log C),eventually_ge_atTop 1] with N w p
  have l : 1 ≤ (N:ℝ) := by exact_mod_cast p
  have z : 0 < (N:ℝ) := by linarith
  have b : log (2*((↑((N*N*J)*(r+1):ℕ):ℝ)+1)) ≤ (N:ℝ)*2+log C := by
    apply (Real.log_le_log (y:= (N:ℝ)^2*C) (by positivity) ?_).trans
    · rw [Real.log_mul (by positivity) c.ne',Real.log_pow]
      push_cast
      linarith only [Real.log_le_sub_one_of_pos z]
    unfold C
    push_cast
    linarith only [one_le_pow₀ l (n:=2)]
  unfold score
  push_cast at b ⊢
  linarith only [w,b,mul_le_mul_of_nonneg_right k (sq_nonneg (N:ℝ)),
    le_mul_of_one_le_left (sq_nonneg (N:ℝ)) a,Nat.cast_nonneg (α:=ℝ) d]

theorem rank_window (p : 0 < k) :
    ∀ᶠ N : ℕ in atTop, k*N*N + 2*(4*k) ≤ 2*(k*N*N) ∧
      4*(2*(k*N*N)) < 3*(N*N*(4*k)) := by
  filter_upwards [eventually_ge_atTop 3] with N l
  have g : 8 ≤ N*N := by have := Nat.mul_le_mul l l; omega
  have i := Nat.mul_le_mul_left k g
  have h : 0 < k*(N*N) := Nat.mul_pos p (by omega)
  constructor
  · nlinarith
  nlinarith
end Hermite
end LogMatrix
end FeedbackProof
end
