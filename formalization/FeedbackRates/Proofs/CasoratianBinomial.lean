module

public import FeedbackRates.Proofs.CasoratianGrid

/-!
# Integer-valued polynomials and a balanced basis for high orders

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}


def bin : ℕ → ℂ[X]
  | 0 => 1
  | j+1 => C ((j+1 : ℂ)⁻¹) * ((X - C (j:ℂ)) * bin j)

theorem bin_graded : graded bin := by
  intro j
  induction j with
  | zero => simp [bin]
  | succ j ih =>
    have u : (j+1 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero j)
    have w := mul_ne_zero (X_sub_C_ne_zero (j:ℂ)) ih.1
    rw [bin]
    exact ⟨mul_ne_zero (C_ne_zero.mpr u) w,by
      rw [natDegree_C_mul u,natDegree_mul (X_sub_C_ne_zero _) ih.1,natDegree_X_sub_C,ih.2,
        add_comm]⟩

theorem pascal (j : ℕ) :
    taylor 1 (bin (j+1)) = bin (j+1) + bin j := by
  induction j with
  | zero => simp [bin,taylor_X]
  | succ j h =>
    have u : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have v : ((j+1 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j+1)
    have a := congrArg (C : ℂ →+* ℂ[X]) (inv_mul_cancel₀ u)
    have b := congrArg (C : ℂ →+* ℂ[X]) (inv_mul_cancel₀ v)
    rw [map_mul,map_one] at a b
    rw [bin,taylor_mul,taylor_C,taylor_mul,map_sub,taylor_X,taylor_C,h,bin]
    simp only [Nat.cast_add,Nat.cast_one,map_add,map_one] at a b ⊢
    linear_combination (norm := ring) 
      - C ((↑j+1+1 : ℂ)⁻¹) * (X-C (↑j:ℂ)) * bin j * a +
      C ((↑j+1 : ℂ)⁻¹) * (X-C (↑j:ℂ)) * bin j * b

def balanced (J l : ℕ) :=
  (bin (l/J)) ^ (J-l%J) * (bin (l/J+1)) ^ (l%J)

theorem balanced_graded (h : 0 < J) : graded (balanced J) := by
  intro l
  have u (j b : ℕ) : bin j ^ b ≠ 0 := pow_ne_zero _ (bin_graded j).1
  exact ⟨mul_ne_zero (u _ _) (u _ _),by
    rw [balanced,natDegree_mul (u _ _) (u _ _),natDegree_pow,natDegree_pow,(bin_graded _).2,
      (bin_graded _).2,mul_add,mul_one,← add_assoc,← add_mul,Nat.sub_add_cancel
        (Nat.mod_lt l h).le,Nat.div_add_mod]⟩

end LogMatrix.Casoratian
end FeedbackProof
end
