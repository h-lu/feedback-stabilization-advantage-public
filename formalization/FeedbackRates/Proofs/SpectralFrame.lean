module

public import FeedbackRates.Proofs.CenteredRadical

/-!
# Denominators for functions of commuting operators

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Window
variable {X : Type}

open Matrix Estimate
variable [Fintype X] [DecidableEq X] {C B Y : ℝ}

/-- A simultaneous eigenbasis defined over algebraic numbers, with eigenvectors in the rows. -/
structure Coordinates (X : Type) [Fintype X] [DecidableEq X] where
  rows : Matrix X X A
  cols : Matrix X X A
  dual : rows * cols = 1

namespace Coordinates
variable (F : Coordinates X)

theorem dual' : F.cols * F.rows = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp F.dual

def operator (a : X → A) := F.cols * diagonal a * F.rows

theorem translate (a : X → A) :
    F.rows * F.operator a = diagonal a * F.rows := by
  rw [operator,← Matrix.mul_assoc,← Matrix.mul_assoc,F.dual,Matrix.one_mul]

theorem op_mul (a b : X → A) :
    F.operator (a*b) = F.operator a * F.operator b := by
  rw [operator,show diagonal (a*b) = diagonal a * diagonal b from
    (diagonal_mul_diagonal a b).symm,operator,Matrix.mul_assoc _ F.rows,F.translate,
    Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem op_smul (v : A) (a : X → A) :
    F.operator (fun x => v * a x) = v • F.operator a := by
  change F.operator (v • a) = _
  rw [operator,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul,operator]

theorem op_const (v : A) : F.operator (fun _ => v) = v • (1 : Matrix X X A) := by
  simpa only [mul_one,operator,diagonal_one,Matrix.mul_one,dual'] using
    F.op_smul v (fun _ => 1)

def frame : Frame X where
  ring := {
    carrier := {a | ∀ i j, IsIntegral ℤ (F.operator a i j)}
    add_mem' := by
      intro a b h k i j
      change IsIntegral ℤ (F.operator (fun x => a x + b x) i j)
      rw [operator,← diagonal_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
      exact (h i j).add (k i j)
    neg_mem' := by
      intro a h i j
      change IsIntegral ℤ (F.operator (fun x => -a x) i j)
      rw [operator,← diagonal_neg,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply]
      exact (h i j).neg
    mul_mem' := by
      intro a b h k i j
      rw [op_mul,Matrix.mul_apply]
      exact IsIntegral.sum _ (fun t _ => (h i t).mul (k t j))
    zero_mem' := by
      intro i j
      change IsIntegral ℤ (F.operator (fun _ => 0) i j)
      rw [operator,diagonal_zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]
      exact isIntegral_zero
    one_mem' := by
      intro i j
      change IsIntegral ℤ (F.operator (fun _ => 1) i j)
      rw [op_const,one_smul,Matrix.one_apply]
      split
      · exact isIntegral_one
      exact isIntegral_zero }
  const v h := by
    intro i j
    rw [op_const,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split
    · rwa [mul_one]
    rw [mul_zero]
    exact isIntegral_zero

theorem entrywise {a : X → A} {v : A}
    (h : (fun x => v*a x) ∈ F.frame.ring) :
    ∀ i j, IsIntegral ℤ (v * F.operator a i j) := by
  intro i j
  exact (show F.operator (fun x => v*a x) i j = v * F.operator a i j from
    (congrArg (fun M : Matrix X X A => M i j) (F.op_smul _ _))) ▸ (h i j)

theorem left_basis (g : G) (a : X → A) :
    conjugate F.rows g * conjugate (F.operator a) g =
      diagonal (fun x => included g (a x)) * conjugate F.rows g := by
  simp only [conjugate,← Matrix.map_mul,F.translate]
  rw [Matrix.map_mul,Matrix.diagonal_map (map_zero (included g))]

theorem spectral_band {q : ℚ} {r : A} (eq : r^n = q)
    (u : IsPrimitiveRoot z n) (p : 0 < n) (d : ι → X → ℕ)
    (h : ∀ i, knows F.frame z (d i)) (l : ∀ i x, d i x < n) (I : Finset ι)
    (T : ℤ) (D : ℕ) :
    ∀ i j, IsIntegral ℤ ((multiplier n q D:A) *
        F.operator (fun x => band n T D r (∑ i ∈ I, d i x)) i j) :=
  F.entrywise (band_clear F.frame eq u p d h l I T D)
end Coordinates

end Window

end Kummer
end FeedbackProof
end
