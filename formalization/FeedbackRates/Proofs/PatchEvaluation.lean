module

public import FeedbackRates.Proofs.PatchInterpolation

/-!
# Multiplicative evaluation and its Taylor expansion on a quadratic cone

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

def coordinate (t : Fin 4 → ℝ) (a : Cell) : ℝ :=
  a 0 * t 0 + a 1 * t 1 + a 2 * t 2 + a 3 * t 3

def cone (t : Fin 4 → ℝ) : Prop := t 0 * t 3 = t 1 * t 2

theorem cone.normal (h : cone t) (k : t 0 ≠ 0) (a : Cell) :
    coordinate t a = t 0 * linear a (t 1 / t 0) (t 2 / t 0) := by
  have b : t 3 = t 1 * t 2 / t 0 := (eq_div_iff k).mpr ((mul_comm _ _).trans h)
  rw [coordinate,linear,b]
  field_simp
  ring

theorem moments.at_cone (h : moments w c K) (y : cone t) (u : t 0 ≠ 0) {j : ℕ} (e : j < K) :
    ∑ i, c i * coordinate t (w i) ^ j = 0 := by
  simp_rw [y.normal u,mul_pow,← mul_assoc,mul_comm (c _) (t 0 ^ j),mul_assoc,
    ← Finset.mul_sum]
  rw [h.real e,mul_zero]

open Kummer.Estimate

theorem moments.truncated (h : moments w c K) (y : cone t) (u : t 0 ≠ 0) :
    ∑ i, c i * trunc K (coordinate t (w i)) = 0 := by
  simp only [trunc,Finset.mul_sum,mul_div_assoc']
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [← Finset.sum_div,h.at_cone y u (Finset.mem_range.mp hj),zero_div]

def atExp (w : ι → Cell) (c : ι → ℝ) (t : Fin 4 → ℝ) :=
  ∑ i, c i * exp (coordinate t (w i))

theorem moments.small {σ : ℝ} (h : moments w c K) (y : cone t) (u : t 0 ≠ 0)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (l : ∀ i, |c i| ≤ exp H)
    (a : ∀ i, |coordinate t (w i)| ≤ B) (s : 0 ≤ σ) :
    |atExp w c t| ≤ exp (2*H + exp σ * B - σ*K) := by
  have b := h.truncated y u
  rw [atExp,← sub_zero (∑ _, _),← b,← Finset.sum_sub_distrib,add_sub_assoc,Real.exp_add]
  refine sum_bound num (Real.exp_pos _).le fun i => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (l i) ((trunc_tail s _ _).trans
    (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left (a i) (Real.exp_pos _).le)
      le_rfl))) (abs_nonneg _) (Real.exp_pos _).le

end LogMatrix.Patch
end FeedbackProof
end
