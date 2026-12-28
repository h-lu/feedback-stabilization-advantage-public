module

public import FeedbackRates.Proofs.ScalePersistence

/-!
# Separating polynomials of linearly growing degree and sixth-power logarithmic height

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Level
variable {s t : Level} {C : ℝ}

variable {A : ℝ}

def step (A B : ℝ) (a : 0 ≤ A) (b : A ≤ B) (n : ℕ) : Level where
  degree := A * (n:ℝ)
  height := B * (n:ℝ)^6
  nonneg := by positivity
  larger := by
    by_cases h : n = 0
    · simp [h]
    have l : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero h
    exact mul_le_mul b (le_self_pow₀ l (by decide)) (by positivity) (a.trans b)

theorem step.adjacent (a : 0 ≤ A) (b : A ≤ B) (n : ℕ) (h : 1 ≤ n) :
    adjacent 64 (step A B a b) n := by
  have r : (n:ℝ)+1 ≤ 2*n := by
    have v : (1:ℝ) ≤ n := by exact_mod_cast h
    linarith
  have p := a.trans b
  simp only [Level.adjacent,dominated,step,Nat.cast_add,Nat.cast_one]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left r a,show 0 ≤ A*(n:ℝ) by positivity]
  · have y := pow_le_pow_left₀ (by positivity) r 6
    linarith only [mul_le_mul_of_nonneg_left y p]
  · linarith [show 0 ≤ A*(n:ℝ) by positivity]
  have y := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ))
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) 6
  linarith [mul_le_mul_of_nonneg_left y p,show 0 ≤ B*(n:ℝ)^6 by positivity]

def sharp (A B : ℝ) (x : ℝ) (n : ℕ) : Prop :=
  ∀ P : ℤ[X], P ≠ 0 → (P.natDegree:ℝ) ≤ A*n →
    bounded P (exp (B*(n:ℝ)^6)) → exp (-(192*A*(A+B)*(n:ℝ)^7)) ≤ |aeval x P|

theorem sequence (k : Transcendental ℚ x) (a : 0 < A) (b : 0 ≤ B) :
    ∃ᶠ n : ℕ in atTop, sharp A B x n := by
  let s := step A (A+B) a.le (le_add_of_nonneg_right b)
  have u : Tendsto (fun n => (s n).height) atTop atTop :=
    ((tendsto_pow_atTop (n:=6) (by decide)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < A+B)
  have v := unbounded k (by norm_num : (1:ℝ) ≤ 64) u
    ((eventually_ge_atTop 1).mono fun n h => step.adjacent _ _ n h)
  refine (v.and_eventually (eventually_ge_atTop 1)).mono ?_
  intro n z P f m l
  have i : 1 ≤ (n:ℝ) := by exact_mod_cast z.2
  have h : s n |>.accepts P := by
    refine ⟨m,(height_bound f l).trans ?_⟩
    change _ ≤ (A+B)*(n:ℝ)^6
    rw [add_mul]
    exact add_le_add (m.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ i (by decide)) a.le))
      le_rfl
  have t := z.1.uniform (by norm_num) f h
  simpa only [s,step,show 3*64*(A*(n:ℝ))*((A+B)*(n:ℝ)^6) =
    192*A*(A+B)*(n:ℝ)^7 by ring] using t

end Level

end Spectrum
end LogMatrix
end FeedbackProof
end
