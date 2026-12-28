module

public import FeedbackRates.Proofs.RefinedTables

/-!
# Exponential interpolation including a small error transverse to the cone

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

open Kummer.Estimate (trunc trunc_bound trunc_tail)
variable {x y : ℝ} {v : Fin 4 → ℝ}

theorem both_truncated (h : Contact.depth w c K R) (d : cone v) (u : v 0 ≠ 0) (x : ℝ) :
    (∑ i, c i * (trunc K (coordinate v (w i)) * trunc R (w i 3*x))) = 0 := by
  simp only [show ∀ a, trunc R a = ∑ e ∈ Finset.range R, a^e/e.factorial from fun a => rfl,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e p
  have q := (h e (Finset.mem_range.mp p)).truncated d u
  convert congrArg (fun z : ℝ => z * (x^e/e.factorial)) q using 1
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [weight,mul_pow]; ring
  rw [zero_mul]

theorem both_tail (s : 0 ≤ ρ) (a : |x| ≤ M) (b : |y| ≤ exp (-ρ)*T)
    (e : E ≤ K) (q : E ≤ ρ*R) :
    |exp (x+y) - trunc K x * trunc R y| ≤ 2*exp (4*M+T-E) := by
  have a' : 0 ≤ M := (abs_nonneg _).trans a
  have d : |y| ≤ T :=
    b.trans (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith)))
  have f : exp ρ * |y| ≤ T := by
    refine (mul_le_mul_of_nonneg_left b (Real.exp_pos ρ).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  have g : exp 1 ≤ 4 := by simpa using (two_bounds 1).1
  rw [Real.exp_add,show exp x * exp y - trunc K x * trunc R y =
      (exp x - trunc K x)*exp y + trunc K x * (exp y - trunc R y) by ring,two_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,Real.abs_exp,abs_mul]
  refine add_le_add ((mul_le_mul (trunc_tail zero_le_one x K) le_rfl
    (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_)
    ((mul_le_mul (trunc_bound x K) (trunc_tail s y R) (by positivity)
      (Real.exp_pos _).le).trans ?_)
  · rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul g a (abs_nonneg _) (by norm_num),le_abs_self y]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
