module

public import FeedbackRates.Proofs.ScaleTransport

/-!
# Uniform cost of linear-size grids and their Taylor remainders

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

open Polynomial
variable {p : ι → ℤ[X]} {α M σ D : ℝ} {j : ℕ}

open Spectrum
variable {L : ℕ} {A : ℝ}

theorem linear_length (L : ℕ) (α : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j < L*n, length (n^6) (L*n) α ^ j ≤ exp ((n:ℝ)^6) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop L,
    dominates 7 ((1+L)*(2+|α|))] with n i h v j e
  have z : (1:ℝ) ≤ n := by exact_mod_cast i
  have b : length (n^6) (L*n) α ≤ exp n := by
    refine le_trans ?_ v
    unfold length
    push_cast
    have w : (n:ℝ)^6 ≤ (n:ℝ)^7 := pow_le_pow_right₀ z (by decide)
    linarith only [mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (2+|α|))]
  have u : (L:ℝ) ≤ n := by exact_mod_cast h
  refine (pow_le_pow_left₀ (by unfold length; positivity) b j).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  apply le_trans _ (pow_le_pow_right₀ z (show 3 ≤ 6 by decide))
  have y : (j:ℝ) ≤ (L:ℝ)*n := by exact_mod_cast e.le
  rw [pow_succ,sq]
  exact mul_le_mul_of_nonneg_right (y.trans (mul_le_mul_of_nonneg_right u (by positivity)))
    (by positivity)

theorem linear_room (L : ℕ) (A B : ℝ) (a : 0 ≤ A) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, K + L*n ≤ n^7 ∧
      2*(2*(n:ℝ)^6)+(n:ℝ)^6+(1+exp σ)*((n^6:ℕ)*B) + A*(n:ℝ)^7 < σ*K := by
  let σ := A+1
  have s : 0 ≤ σ := by unfold σ; positivity
  refine ⟨σ,s,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop L,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (5+(1+exp σ)*B+σ*L))]
    with n h b y
  have i : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have w : L*n ≤ n^7 := by
    apply le_trans (Nat.mul_le_mul_right _ b)
    rw [← sq]
    exact Nat.pow_le_pow_right h (by decide)
  refine ⟨n^7-L*n,by omega,?_⟩
  have z := mul_lt_mul_of_pos_right y (show 0 < (n:ℝ)^6 by positivity)
  have t := mul_le_mul_of_nonneg_left (le_self_pow₀ i (by decide : 6 ≠ 0))
    (show 0 ≤ σ*(L:ℝ) by positivity)
  rw [Nat.cast_sub w]
  push_cast
  change (5+(1+exp σ)*B+σ*L)*(n:ℝ)^6 < n*(n:ℝ)^6 at z
  unfold σ at *
  linarith

end LogMatrix.Patch
end FeedbackProof
end
