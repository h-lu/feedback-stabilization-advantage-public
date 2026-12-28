module

public import FeedbackRates.Proofs.RankHeight
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Euclidean estimates without a factorial in the volume bound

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
variable [Fintype ι] [DecidableEq ι]
  {M X E : Matrix ι ι ℂ} {Z : Matrix ι ι A}

open scoped ComplexOrder

def energy (x : κ → ℂ) [Fintype κ] := ∑ j, ‖x j‖^2

omit [DecidableEq ι] in
theorem trace_gram (M : Matrix ι ι ℂ) :
    (M * Mᴴ).trace = ↑(∑ i, energy (M.row i)) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,energy,Complex.normSq_eq_norm_sq,Complex.ofReal_sum,Matrix.row]

theorem unit_volume (b : ∑ i, energy (M.row i) ≤ Fintype.card ι) : ‖M.det‖ ≤ 1 := by
  have h := posSemidef_self_mul_conjTranspose M
  let x := h.isHermitian.eigenvalues
  have e : (∑ i, energy (M.row i)) = ∑ i, x i := by
    apply Complex.ofReal_injective
    rw [← trace_gram,h.isHermitian.trace_eq_sum_eigenvalues,Complex.ofReal_sum]
    rfl
  have l : (∏ i, x i) ≤ 1 := by
    refine le_trans (Finset.prod_le_prod₀ (fun i _ => h.eigenvalues_nonneg i)
      (g:=fun i => exp (x i-1)) (fun i _ => ?_)) ?_
    · exact (sub_add_cancel (x i) 1).symm.trans_le (Real.add_one_le_exp _)
    rw [← Real.exp_sum,Finset.sum_sub_distrib,← e,Real.exp_le_one_iff]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sub_nonpos] using b
  have q : ‖M.det‖^2 = ∏ i, x i := by
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def,
      ← det_conjTranspose,← det_mul,h.isHermitian.det_eq_prod_eigenvalues,Complex.ofReal_prod]
    rfl
  nlinarith [q.trans_le l]

theorem energy_mul [Fintype κ] (c : ℂ) (x : κ → ℂ) :
    energy (fun j => c*x j) = ‖c‖^2 * energy x := by
  simp only [energy,norm_mul,mul_pow,Finset.mul_sum]

theorem volume (f : ι → ℝ) (h : ∀ i, energy (M.row i) ≤ exp (2*f i)) :
    ‖M.det‖ ≤ exp (∑ i, f i) := by
  let D := diagonal fun i => (exp (-f i):ℂ)
  have u : ∀ i, energy ((D * M).row i) ≤ 1 := by
    intro i
    have e : (D * M).row i = fun j => (exp (-f i):ℂ) * M.row i j := by
      funext j
      exact Matrix.diagonal_mul _ _ _ _
    rw [e,energy_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    refine (mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)).trans ?_
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    linarith
  have v := unit_volume (M:=D*M) ((Finset.sum_le_card_nsmul _ _ 1 (fun i _ => u i)).trans
    (by simp))
  have p : ‖D.det‖ = (exp (∑ i, f i))⁻¹ := by
    rw [det_diagonal,norm_prod]
    simp only [Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    rw [← Real.exp_sum,Finset.sum_neg_distrib,Real.exp_neg]
  rw [det_mul,norm_mul,p,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at v
  exact v

theorem uniform (h : ∀ i, energy (M.row i) ≤ exp (2*B)) :
    ‖M.det‖ ≤ exp (Fintype.card ι * B) := by
  simpa using volume (M:=M) (fun _ => B) h

end Estimate

end Kummer
end FeedbackProof
end
