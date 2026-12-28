module

public import FeedbackRates.Proofs.ScaleTransfer

/-!
# Dyadic levels with degree proportional to n times the logarithm of n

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

open Spectrum.Level
namespace Dyadic
variable {J r : ℕ}

def power (r : ℕ) : ℕ := 2^r

def order (J r : ℕ) := (r*power r)/J

theorem next (r : ℕ) : power (r+1) = 2*power r := by rw [power,pow_succ',power]

theorem less (r : ℕ) : r < power r := Nat.lt_two_pow_self

theorem grow : Tendsto power atTop atTop :=
  tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => (less n).le) tendsto_id

theorem order_le (J r : ℕ) : order J r ≤ power r * power r :=
  (Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ (less _).le)

def level (J : ℕ) (B : ℝ) (y : 1 ≤ B) (r : ℕ) : Level where
  degree := ((r:ℝ)*power r)/J
  height := B*(power r:ℝ)^6
  nonneg := by positivity
  larger := by
    have h : 1 ≤ (power r:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (less r)
    have q : (r:ℝ) ≤ power r := by exact_mod_cast (less r).le
    by_cases v : J = 0
    · rw [v,Nat.cast_zero,div_zero]
      exact mul_nonneg (zero_le_one.trans y) (by positivity)
    have w : 1 ≤ (J:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero v
    exact (div_le_self (by positivity) w).trans ((mul_le_mul_of_nonneg_right q
      (Nat.cast_nonneg _)).trans (by
      rw [← sq]
      exact (pow_le_pow_right₀ h (by decide : 2 ≤ 6)).trans
        (le_mul_of_one_le_left (by positivity) y)))

theorem neighborhood (J : ℕ) (y : 1 ≤ B) (r : ℕ) (v : 1 ≤ r) :
    adjacent 64 (level J B y) r := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast v
  have b := zero_le_one.trans y
  have p : 0 ≤ (r:ℝ)*power r := by positivity
  simp only [Level.adjacent,dominated,level,next,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (power r))]
  · exact le_of_eq (by ring)
  · rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) (power r)]
  have g : 0 ≤ B*(power r:ℝ)^6 := by positivity
  linarith

end Dyadic

end LogMatrix.Patch
end FeedbackProof
end
