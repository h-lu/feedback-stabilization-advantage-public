module

public import FeedbackRates.Proofs.PacketScores

/-!
# Cauchy–Binet with all ordered selections of columns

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

variable {R : Type} [CommRing R]

theorem rows_mul (U : Matrix ι κ R) (V : Matrix κ ι R) :
    (U*V).det = ∑ f : ι → κ, (∏ i, U i (f i)) * (V.submatrix f id).det := by
  let F := (detRowAlternating (n:=ι) (R:=R)).toMultilinearMap
  have e : (U * V).row = fun i => ∑ j, U i j • V.row j := by
    funext i j
    simp [Matrix.row,Matrix.mul_apply,Finset.sum_apply]
  change F (U * V).row = _
  rw [e,F.map_sum (α:=fun _ => κ) (fun i j => U i j • V.row j)]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact F.map_smul_univ (fun i => U i (f i)) (fun i => V.row (f i))

theorem permuted_rows (U : Matrix ι κ R) (V : Matrix κ ι R) (σ : Equiv.Perm ι) :
    (∑ f : ι → κ, ((Equiv.Perm.sign σ:ℤ):R) *
      (∏ i, U (σ i) (f i)) * (V.submatrix f id).det) = (U*V).det := by
  rw [rows_mul]
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl κ)) _ _ fun f => ?_
  have b : ∏ i, U (σ i) (f i) = ∏ i, U i ((σ.arrowCongr (Equiv.refl κ) f) i) := by
    rw [← Equiv.prod_comp σ (fun i => U i ((σ.arrowCongr (Equiv.refl κ) f) i))]
    simp
  have c : (V.submatrix (σ.arrowCongr (Equiv.refl κ) f) id).det =
      ((Equiv.Perm.sign σ : ℤ):R) * (V.submatrix f id).det := by
    rw [← Equiv.Perm.sign_inv σ,← Matrix.det_permute]
    rfl
  rw [b,c]
  ring

theorem all_minors (U : Matrix ι κ R) (V : Matrix κ ι R) :
    (∑ f : ι → κ, (U.submatrix id f).det * (V.submatrix f id).det) =
      (Fintype.card ι).factorial * (U*V).det := by
  simp only [det_apply' (U.submatrix id _),Finset.sum_mul,submatrix_apply,id_eq]
  rw [Finset.sum_comm]
  simp only [permuted_rows,Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

theorem gram_minors (M : Matrix ι κ ℂ) :
    (∑ f : ι → κ, ‖(M.submatrix id f).det‖^2) =
      (Fintype.card ι).factorial * (M*Mᴴ).det.re := by
  have t := all_minors M Mᴴ
  simp only [← conjTranspose_submatrix,det_conjTranspose,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at t
  simpa only [Complex.re_sum,Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using congrArg Complex.re t

omit [Fintype κ] in
theorem injective_columns (U : Matrix ι κ R) (f : ι → κ)
    (u : (U.submatrix id f).det ≠ 0) : Function.Injective f := by
  intro i j h
  by_contra k
  exact u (det_zero_of_column_eq k (fun _ => by simp [h]))

end Estimate

end Kummer
end FeedbackProof
end
