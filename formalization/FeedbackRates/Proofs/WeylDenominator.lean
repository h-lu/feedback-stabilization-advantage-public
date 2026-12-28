module

public import FeedbackRates.Proofs.WeylDichotomy

/-!
# A common integral denominator for the entire table of corrected matrices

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

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

variable {H J : ι → ℕ} {L : ℕ} {q : Shape ι}

variable {a b : ℚ}

theorem single_clear (p : 0 < n) (v : w^n=a) (b : k ≤ n) :
    IsIntegral ℤ ((a.den:A)*w^k) := by
  simpa using clear_one (D:=1) p v (by simpa)

theorem power_clear (p : 0 < n) (v : w^n=a) : clears a.den (power n w) := by
  intro i j
  rw [power,Matrix.diagonal_apply]
  split
  · exact single_clear p v i.isLt.le
  simpa using (isIntegral_zero (R:=ℤ) (B:=A))

theorem correction_clear (p : 0 < n) (l : z^n=1)
    (v : w^n=a) (h : s^n=b) (e : k ≤ n) (f : d ≤ n) :
    IsIntegral ℤ (((a⁻¹).den*(b⁻¹).den:ℕ) * correction z w s k d : A) := by
  have y := (IsIntegral.of_pow p (l.symm ▸ (isIntegral_one (R:=ℤ) (B:=A)) :
    IsIntegral ℤ (z^n))).pow (k*d)
  have j := single_clear p (w:=w⁻¹) (a:=a⁻¹) (by rw [inv_pow,v,Rat.cast_inv]) f
  have i := single_clear p (w:=s⁻¹) (a:=b⁻¹) (by rw [inv_pow,h,Rat.cast_inv]) e
  rw [correction,Nat.cast_mul,mul_inv,mul_inv,inv_inv,← inv_pow,← inv_pow]
  convert y.mul (j.mul i) using 1
  ring

def common (n : ℕ) (a b : ℚ) :=
  (a⁻¹).den*(b⁻¹).den * (n*(a⁻¹).den*b.den*(n*a.den)*(b⁻¹).den)

theorem probe_clear (p : 0 < n) (l : z^n=1)
    (v : w^n=a) (h : s^n=b) (e : k ≤ n) (f : d ≤ n) :
    clears (common n a b) (probe n z w s k d) := by
  have x : w⁻¹^n = (↑a⁻¹:A) := by rw [inv_pow,v,Rat.cast_inv]
  have y : s⁻¹^n = (↑b⁻¹:A) := by rw [inv_pow,h,Rat.cast_inv]
  have u := (((clears.cyclic_matrix p l x).mul (power_clear p h)).mul
    (clears.cyclic_matrix p l v)).mul (power_clear p y)
  intro i j
  rw [probe,Matrix.smul_apply,smul_eq_mul,common,Nat.cast_mul,mul_mul_mul_comm]
  exact (correction_clear p l v h e f).mul (u i j)

theorem common_size (p : 0 < n) (a b : ℚ)
    (x : a.den ≤ n) (y : b.den ≤ n) (i : (a⁻¹).den ≤ n) (j : (b⁻¹).den ≤ n) :
    0 < common n a b ∧ common n a b ≤ n^8 := by
  have d (a : ℚ) := Rat.den_pos a
  unfold common
  constructor
  · exact Nat.mul_pos (Nat.mul_pos (d _) (d _))
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p (d _)) (d _))
        (Nat.mul_pos p (d _))) (d _))
  exact (Nat.mul_le_mul (Nat.mul_le_mul i j)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ i) y)
      (Nat.mul_le_mul_left _ x)) j)).trans_eq (by ring)

end Weyl

end Clock

end Kummer
end FeedbackProof
end
