module

public import FeedbackRates.Proofs.FullMinors

/-!
# Bounds on Gram determinants from arbitrary full minors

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

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

open Matrix
variable [Fintype ι] [Fintype κ]
  {M X E : Matrix ι κ ℂ} {Z : Matrix ι κ A}

variable [DecidableEq ι]

def content (M : Matrix ι κ ℂ) := (M * Mᴴ).det.re
def logVolume (M : Matrix ι κ ℂ) := log (content M) / 2

omit [Fintype κ] in
theorem permuted_selection (M : Matrix ι κ ℂ) (c : ι ↪ κ) (σ : Equiv.Perm ι) :
    ‖(M.submatrix id (c ∘ σ)).det‖ = ‖(M.submatrix id c).det‖ := by
  have e : M.submatrix id (c ∘ σ) = (M.submatrix id c).submatrix id σ := rfl
  rw [e,det_permute',norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem gram_lower (M : Matrix ι κ ℂ) (c : ι ↪ κ) :
    ‖(M.submatrix id c).det‖^2 ≤ content M := by
  let j : Equiv.Perm ι ↪ (ι → κ) := ⟨fun σ => c ∘ σ,fun σ τ k =>
    Equiv.ext (fun i => c.injective (congrFun k i))⟩
  have e := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun f => ‖(M.submatrix id f).det‖^2) (Finset.subset_univ (Finset.univ.map j))
    (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_map,gram_minors] at e
  have t (σ : Equiv.Perm ι) : ‖(M.submatrix id (j σ)).det‖ = ‖(M.submatrix id c).det‖ :=
    permuted_selection M c σ
  simp only [t,Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul] at e
  exact le_of_mul_le_mul_left e (by exact_mod_cast Nat.factorial_pos _)

theorem gram_upper (M : Matrix ι κ ℂ) (a : ∀ c : ι ↪ κ, ‖(M.submatrix id c).det‖ ≤ exp B) :
    content M ≤ exp (Fintype.card κ + 2*B) := by
  have b (f : ι → κ) : ‖(M.submatrix id f).det‖^2 ≤ exp (2*B) := by
    by_cases u : (M.submatrix id f).det = 0
    · rw [u,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity
    rw [two_mul,Real.exp_add,sq]
    exact mul_self_le_mul_self (norm_nonneg _) (a ⟨f,injective_columns M f u⟩)
  have e := Finset.sum_le_card_nsmul Finset.univ _ _ (fun f _ => b f)
  rw [gram_minors,Finset.card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow] at e
  have p : (0:ℝ) < ↑(Fintype.card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ p
  refine e.trans ?_
  have k := (div_le_iff₀ p).mp
    (Real.pow_div_factorial_le_exp (Fintype.card κ) (Nat.cast_nonneg _) (Fintype.card ι))
  rw [Real.exp_add,mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (Real.exp_pos _).le

theorem volume_pair (M : Matrix ι κ ℂ) (a : ∀ c : ι ↪ κ, ‖(M.submatrix id c).det‖ ≤ exp B)
    (v : ∃ c : ι ↪ κ, exp B ≤ ‖(M.submatrix id c).det‖) :
    B ≤ logVolume M ∧ logVolume M ≤ B + Fintype.card κ / 2 := by
  obtain ⟨c,h⟩ := v
  have u : exp (2*B) ≤ content M := by
    rw [two_mul,Real.exp_add,← sq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h _).trans (gram_lower M c)
  have p := (Real.exp_pos _).trans_le u
  have k := (Real.le_log_iff_exp_le p).mpr u
  have v := (Real.log_le_iff_le_exp p).mpr (gram_upper M a)
  unfold logVolume
  constructor <;> linarith

end Estimate

end Kummer
end FeedbackProof
end
