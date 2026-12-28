module

public import FeedbackRates.Proofs.ContactLevels

/-!
# Control of the monomial coefficients and frequencies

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


theorem budget (p : 61441 ≤ n) {j : ℕ} (h : j ≤ order n) :
    exp (40*n)^j ≤ exp (side n) := by
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have v : 40*n^2 ≤ n^7 := by
    have a : 40 ≤ n^5 := (show 40 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
    exact (Nat.mul_le_mul_right (n^2) a).trans_eq (by ring)
  have t : j*(40*n) ≤ side n := by
    apply (Nat.mul_le_mul_right _ h).trans
    unfold order side
    exact (show n*thin n*(40*n) = 40*n^2 * thin n by ring).trans_le (Nat.mul_le_mul_right _ v)
  exact_mod_cast t

theorem weights (p : 61441 ≤ n) (h : e < thin n) :
    exp (2*side n) * (side n:ℝ)^e ≤ exp (3*side n) := by
  have a := (raised (n:=n) (by omega)).1
  have b := (levels (n:=n) (by omega)).2.1
  have u := pow_le_pow_left₀ (Nat.cast_nonneg _) (a.trans
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (10:ℝ)*n ≤ 40*n))) e
  apply (mul_le_mul_of_nonneg_left (u.trans (budget p (h.le.trans b))) (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem width (p : 61441 ≤ n) (a : 2+|α| ≤ n)
    (h : j < order n) :
    length (side n) (order n) α ^ j ≤ exp (side n) := by
  have h' : 1 ≤ n := by omega
  obtain ⟨_,_,d,b,_⟩ := levels h'
  have v : side n ≤ high n := Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*n)
  have f : 1+(order n:ℝ) ≤ 1+high n := by exact_mod_cast Nat.add_le_add_left (d.trans v) 1
  have g : 2+|α| ≤ 1+high n := a.trans ((Nat.cast_le.mpr (b.trans v)).trans
    (le_add_of_nonneg_left zero_le_one))
  have t : length (side n) (order n) α ≤ exp (40*n) := by
    apply le_trans _ (heights h').2
    rw [show length (side n) (order n) α =
        (side n:ℝ)*((1+order n)*(2+|α|)) by unfold length; ring, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul f g (by positivity) (by positivity)) (by positivity)
  exact (pow_le_pow_left₀ (by unfold length; positivity) t _).trans (budget p h.le)

end Contact
end LogMatrix.Patch
end FeedbackProof
end
