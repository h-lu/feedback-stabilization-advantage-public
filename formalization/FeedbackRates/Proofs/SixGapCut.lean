module

public import FeedbackRates.Proofs.SixGapInput

/-!
# A rational tolerance valid for every choice of base entry

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

open LogMatrix.Patch.Contact.Divided
open Eff LogTest
variable {Q : Query} {f : Query → ℕ} {i j : Fin 4}

def cut (N : ℕ) : ℚ := 1/4^(2^102*N^6)

theorem cut_pos (N : ℕ) : 0 < cut N := by
  unfold cut
  positivity

@[fun_prop] theorem c_cut : Computable cut := by unfold cut; fun_prop

theorem cut_le (N : ℕ) : (cut N:ℝ) ≤ exp (-((2:ℝ)^102*N^6)) := by
  have h := (Patch.two_bounds (2^102*N^6)).1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [cut,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) h

theorem provision (h : 1 ≤ N) :
    (N:ℝ)^2 * cut N ≤ exp (-(2*N)) * margin N N N := by
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast h
  have b : (N:ℝ) ≤ exp N := by linarith [Real.add_one_le_exp N]
  have v := pow_le_pow_right₀ a (show 1 ≤ 6 by decide)
  rw [pow_one] at v
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg N) b 2)
    (cut_le N) (by exact_mod_cast (cut_pos N).le) (by positivity)) ?_
  rw [sq,← Real.exp_add,← Real.exp_add,margin,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem under_radius (h : 1 ≤ N) :
    (N:ℝ)*margin N N N ≤ 2*radius (budget N N N) := by
  have b : N ≤ budget N N N := by
    unfold budget
    exact (Nat.le_mul_of_pos_left _ (by positivity))
  rw [margin_eq]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (sq_nonneg _)).trans
    ((absorb _).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))

theorem crossing (hx : x ≠ 0) (hy : y ≠ 0) (a : cost N x) (b : cost N y)
    (p : 1 ≤ N) (e : |u/x-v/y| ≤ cut N) :
    |x*v-y*u| ≤ exp (-(2*N))*margin N N N := by
  have g : x*v-y*u = -(x*y*(u/x-v/y)) := by field_simp; ring
  rw [g,abs_neg,abs_mul,abs_mul]
  have r : |x| * |y| ≤ (N:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul a.1 b.1 (abs_nonneg _) (Nat.cast_nonneg _)
  exact (mul_le_mul r e (abs_nonneg _) (sq_nonneg _)).trans (provision p)

theorem tilt (hx : x ≠ 0) (a : cost N x)
    (e : |x*v-y*u| ≤ exp (-(2*N))*margin N N N) :
    |v-u/x*y| ≤ margin N N N := by
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hx)
  rw [← abs_mul,show x*(v-u/x*y) = x*v-y*u by field_simp]
  exact e.trans (mul_le_mul_of_nonneg_right (a.nonzero hx) (Real.exp_pos _).le)

end Torus.SixGap
end FeedbackProof
end
