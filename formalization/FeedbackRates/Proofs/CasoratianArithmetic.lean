module

public import FeedbackRates.Proofs.CasoratianLattice

/-!
# An inequality on ranks, orders and the side length only

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}
variable {t : ι → ℝ} {E : ℕ}
variable {A D : ℕ} {S R : ℝ}
variable [Fintype κ] {T : ℕ} {δ : ℝ}
open Kummer (Shape)
open Kummer.Sheets (permits transform substitute)
open Kummer.Estimate (cost pair_bound pairing)
open Patch (linear Cell coordinate cone)
variable {ρ : Type} [Fintype ρ] {f : ρ → ℝ} {E' : Fin 4 → ρ → ℕ}
  {w : ι → Cell} {v : ι → ρ → ℕ} {Q : Shape ρ}

variable {s r C U W : ℕ}

def condition (N K T U s r W : ℕ) :=
  (N*K-(T+K)*W)*(r*T) ≤ N*K*((2+4^r)*U+(9+s)*K)

theorem slope_bound (j : J ≤ 2^s*K) (B : ℝ) :
    slope K J B s ≤ 2*B+(9+s)*K := by
  have w : (2:ℝ)^s ≤ exp s := by
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp 1]) s
  have h : (J:ℝ) ≤ K*exp s := by
    rw [mul_comm]
    exact le_trans (by exact_mod_cast j : (J:ℝ) ≤ 2^s*K)
      (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg _))
  have l : J*exp (-(s:ℝ)) ≤ K := by rw [Real.exp_neg,← div_eq_mul_inv]; exact
    (div_le_iff₀ (Real.exp_pos _)).mpr h
  unfold slope
  linarith

theorem condition_of_estimate (j : J ≤ 2^s*K)
    (e : ∀ δ : ℝ, 0 ≤ δ → δ + (T+(K:ℝ))*W ≤ (N:ℝ)*K →
      δ * gain T U r ≤ (N:ℝ)*K * slope K J U s) :
    condition N K T U s r W := by
  unfold condition
  by_cases d : (T+K)*W ≤ N*K
  · let δ := (N:ℝ)*K - (T+(K:ℝ))*W
    have q : 0 ≤ δ := sub_nonneg.mpr (by exact_mod_cast d)
    have y := e δ q (sub_add_cancel _ _).le
    have g := y.trans (mul_le_mul_of_nonneg_left (slope_bound j U) (by positivity))
    have z : δ*((exp r-1)*U) ≤ (N:ℝ)*K*((4:ℝ)^r*U) := by
      have p : exp r-1 ≤ (4:ℝ)^r := by linarith [(Patch.two_bounds r).1]
      exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)) q)
        (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_sub d]
    push_cast
    unfold gain at g
    change δ*((r:ℝ)*T) ≤ _
    linarith only [g,z]
  rw [Nat.sub_eq_zero_of_le (not_le.mp d).le,zero_mul]
  exact Nat.zero_le _

theorem ranks (j : 0 < J) (k : 0 < K) (e : 0 < T) (js : J ≤ 2^s*K)
    (x : Function.Injective t) (l : ∀ i, |t i| ≤ U)
    (z : 0 < D) (u : (D:ℝ) ≤ exp U) (p : ∀ i, (D:ℂ)*powers t i ∈ integral)
    (v : ∀ a i, V a i ∈ integral) (h : ∀ a, o a ≤ J) (a : ample V o K)
    (w : (moments t V o).rank ≤ W) :
    condition (Fintype.card ι) K T U s r W := by
  apply condition_of_estimate js
  intro δ q d
  exact asymptotic j k e (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    x l z u p v h a q ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w) (by positivity))).trans d)

end LogMatrix.Casoratian
end FeedbackProof
end
