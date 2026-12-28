module

public import FeedbackRates.Proofs.ContactScales

/-!
# Existence at the full length and transverse orders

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


def valid (n : ℕ) (c : Point n → ℝ) :=
  relation (lattice n) c (high n) (2*thin n) (2*side n)

theorem room (p : 61441 ≤ n) :
    24*(2*thin n*(high n*(high n*high n)))*(160*n^2) < Fintype.card (Point n) := by
  have h : 1 ≤ n := by omega
  have v : 61440 < n^2 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) n)
  have b := (levels h).1
  rw [points,high,side]
  convert Nat.mul_lt_mul_of_pos_right v
    (show 0 < n^26 * thin n ^ 4 by positivity) using 1 <;> ring

theorem fits (p : 61441 ≤ n) : 40*(n:ℝ) ≤ side n := by
  have h : 1 ≤ n := by omega
  obtain ⟨a,_,_,_,_⟩ := levels h
  have y : 40 ≤ thin n :=
    (show 40 ≤ n by omega).trans ((Nat.le_self_pow (by decide) _).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 2^n by positivity)))
  rw [mul_comm]
  exact_mod_cast Nat.mul_le_mul (Nat.le_self_pow (by decide : 7 ≠ 0) n) y

theorem arrays (p : 61441 ≤ n) :
    ∃ c, relation (lattice n) c (high n) (2*thin n) (side n) := by
  have h : 1 ≤ n := by omega
  obtain ⟨a,b,v,_,y⟩ := levels h
  obtain ⟨num,z⟩ := heights h
  have k : 1 ≤ (n:ℝ) := by exact_mod_cast h
  apply choose (inside n) (by exact_mod_cast y) (num.trans (Real.exp_le_exp.mpr (fits p)))
    (by positivity) _ _ z (room p)
  · unfold high
    push_cast
    have g : (thin n:ℝ) ≤ n * (side n:ℝ) := by
      exact (Nat.cast_le.mpr (b.trans v)).trans (le_mul_of_one_le_left (by positivity) k)
    linarith only [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) n)]
  push_cast
  have x := one_le_pow₀ (n:=2) k
  linarith

theorem supply (p : 61441 ≤ n) : ∃ c, valid n c := by
  obtain ⟨c,u,z,l,d⟩ := arrays p
  exact ⟨c,u,z,fun i => (l i).trans (Real.exp_le_exp.mpr
    (by linarith [Nat.cast_nonneg (α:=ℝ) (side n)])),d⟩

end Contact
end LogMatrix.Patch
end FeedbackProof
end
