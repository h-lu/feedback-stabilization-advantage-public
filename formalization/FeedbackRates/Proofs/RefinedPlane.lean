module

public import FeedbackRates.Proofs.RefinedRemainder

/-!
# A vertical correction and the two Taylor orders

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

def defect (t : Fin 4 → ℝ) := t 3 - t 1*t 2/t 0

def flat (t : Fin 4 → ℝ) := ![t 0, t 1, t 2, t 1*t 2/t 0]

theorem flat_cone (u : t 0 ≠ 0) : cone (flat t) := by
  change t 0 * (t 1*t 2/t 0) = t 1*t 2
  exact mul_div_cancel₀ _ u

theorem resolve (b : Cell) (t : Fin 4 → ℝ) :
    coordinate t b = coordinate (flat t) b + b 3 * defect t := by
  simp [coordinate,flat,defect]
  ring

theorem scaled_error (b : Cell) (g : box T b) (z : |defect t| ≤ exp (-ρ)) :
    |(b 3:ℝ) * defect t| ≤ exp (-ρ)*T := by
  rw [abs_mul,Nat.abs_cast,mul_comm]
  exact mul_le_mul z (Nat.cast_le.mpr (g 3)) (by positivity) (Real.exp_pos _).le

theorem flat_bound (b : Cell) (g : box T b) (f : cost B t)
    (s : 0 ≤ ρ) (z : |defect t| ≤ exp (-ρ)) :
    |coordinate (flat t) b| ≤ T*(B+1) := by
  rw [eq_sub_of_add_eq (resolve b t).symm,mul_add,mul_one]
  exact (abs_sub _ _).trans (add_le_add (f.size g) ((scaled_error b g z).trans
    (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith)))))

theorem tube (h : Contact.depth w c K R) (u : t 0 ≠ 0) (f : cost B t)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (y : ∀ i, |c i| ≤ exp H) (g : ∀ i, box T (w i))
    (s : 0 ≤ ρ) (z : |defect t| ≤ exp (-ρ)) (e : E ≤ K) (q : E ≤ ρ*R) :
    |atExp w c t| ≤ exp (2*H) * (2*exp (4*(T*(B+1))+T-E)) := by
  have v := both_truncated h (flat_cone u) u (defect t)
  rw [atExp,← sub_zero (∑ _, _),← v,← Finset.sum_sub_distrib]
  refine sum_bound num (by positivity) fun i => ?_
  rw [← mul_sub,abs_mul,resolve (w i) t]
  exact mul_le_mul (y i) (both_tail s (flat_bound _ (g i) f s z) (scaled_error _ (g i) z)
    e q) (abs_nonneg _) (Real.exp_pos _).le
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
