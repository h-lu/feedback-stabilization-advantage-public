module

public import FeedbackRates.Proofs.ContactSupply

/-!
# A lattice whose transverse width is within a logarithmic power of the side length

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


def thin (n : ℕ) := n^2 * 2^n
def side (n : ℕ) := n^7 * thin n
def high (n : ℕ) := 2*n*side n
def order (n : ℕ) := n*thin n
abbrev Point (n : ℕ) := Fin 4 → Fin (side n)
def lattice (n : ℕ) (i : Point n) : Cell := fun j => (i j).val

theorem points (n : ℕ) : Fintype.card (Point n) = (side n)^4 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem inside (n : ℕ) (i : Point n) : box (side n) (lattice n i) := fun j => (i j).isLt.le

theorem levels (h : 1 ≤ n) : 0 < thin n ∧ thin n ≤ order n ∧ order n ≤ side n ∧
    n ≤ side n ∧ 0 < side n := by
  have a : 0 < thin n := by unfold thin; positivity
  have y := Nat.le_self_pow (by decide : 7 ≠ 0) n
  unfold order side
  exact ⟨a,Nat.le_mul_of_pos_left _ h,Nat.mul_le_mul_right _ y,
    y.trans (Nat.le_mul_of_pos_right _ a),by positivity⟩

theorem raised (h : 1 ≤ n) :
    (side n:ℝ) ≤ exp (10*n) ∧ (high n:ℝ) ≤ exp (12*n) := by
  have y : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have b : (n:ℝ) ≤ exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
  have e : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have a : (side n:ℝ) ≤ exp (10*n) := by
    unfold side thin
    push_cast
    apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) b 7)
      (mul_le_mul (pow_le_pow_left₀ (by positivity) b 2)
        (pow_le_pow_left₀ (by norm_num) e n) (by positivity) (by positivity))
        (by positivity) (by positivity))
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
      ← Real.exp_add]
    apply le_of_eq
    congr 1
    push_cast
    ring
  refine ⟨a,?_⟩
  unfold high
  push_cast
  apply le_trans (mul_le_mul (mul_le_mul e b (by positivity) (by positivity)) a
    (by positivity) (by positivity))
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem heights (h : 1 ≤ n) :
    (Fintype.card (Point n):ℝ) ≤ exp (40*n) ∧
    (side n:ℝ)*(1+(high n:ℝ))^2 ≤ exp (40*n) := by
  have y : 1 ≤ (n:ℝ) := by exact_mod_cast h
  obtain ⟨a,b⟩ := raised h
  constructor
  · rw [points,Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) a 4).trans ?_
    rw [← Real.exp_nat_mul]
    exact le_of_eq (by push_cast; ring_nf)
  have z : 1+(high n:ℝ) ≤ exp (13*n) := by
    have p : (2:ℝ) ≤ exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
    have q : 1 ≤ exp (12*n) := Real.one_le_exp_iff.mpr (by positivity)
    apply le_trans (b:=exp n * exp (12*n))
    · nlinarith only [p,b,q]
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  refine (mul_le_mul a (pow_le_pow_left₀ (by positivity) z 2)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

end Contact
end LogMatrix.Patch
end FeedbackProof
end
