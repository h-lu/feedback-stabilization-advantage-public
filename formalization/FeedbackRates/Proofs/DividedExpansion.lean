module

public import FeedbackRates.Proofs.DividedArrays

/-!
# Four-coordinate binomial coefficients after translation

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

open Real (sqrt)
variable {g C : ℕ}

variable {a : Grid T → ℤ}

def multi (w : ι → Cell) (c : ι → ℝ) (l : Cell) :=
  factor w (factor w (factor w (factor w c 0 (l 0)) 1 (l 1)) 2 (l 2)) 3 (l 3)

def width (l : Cell) := ∑ d, l d

theorem multi_depth {l : Cell} (h : depth w c (K+width l) (R+width l)) :
    depth w (multi w c l) K R := by
  apply factor_depth
  apply factor_depth
  apply factor_depth
  apply factor_depth
  rw [width,Fin.sum_univ_four] at h
  convert h using 1 <;> ring

omit [Fintype ι] in
theorem multi_bound (b : ∀ i, box T (w i))
    (z : ∀ i, Zval (c i)) (h : ∀ i, |c i| ≤ exp H) (l : Cell) :
    (∀ i, Zval (multi w c l i)) ∧ (∀ i, |multi w c l i| ≤ exp (H+4*T)) := by
  constructor
  · unfold multi
    repeat' apply factor_integral
    exact z
  rw [show H+4*(T:ℝ) = H+T+T+T+T by ring]
  unfold multi
  repeat' apply factor_size b
  exact h

theorem maximum (l : Cell) (h : box n l) : width l ≤ 4*n := by
  rw [width,Fin.sum_univ_four]
  linarith [h 0,h 1,h 2,h 3]

theorem propagated (b : cost B t) (u : t 0 ≠ 0) (q : cone t)
    (x : 24+(1+exp 1)*B < C) (p : 0 < T) (v : permitted T C n a)
    {l : Cell} (m : width l ≤ 4*n) :
    atExp (cells T) (multi (cells T) (fun i => (a i:ℝ)) l) t = 0 := by
  have d : depth (cells T) (fun i => (a i:ℝ)) (C*T+width l) (1+width l) :=
    restrict (test_integral.mp v.2.2) (by omega) (by omega)
  have z := multi_depth d 0 Nat.zero_lt_one
  have e : moments (cells T) (multi (cells T) (fun i => (a i:ℝ)) l) (C*T) := by
    simpa only [moments,weight,pow_zero,mul_one] using z
  obtain ⟨i,j⟩ := multi_bound (covers T) (fun _ => Zval.cast _) v.bound l
  apply e.exact q u _ j i (covers T) b zero_le_one
  · push_cast
    have r := mul_lt_mul_of_pos_right x (show (0:ℝ) < T by exact_mod_cast p)
    linarith
  exact (volume T).trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) T]))
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
