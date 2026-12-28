module

public import FeedbackRates.Proofs.CommonEmbedding
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Factorization estimates for twists by characters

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

variable {τ R S : Type} [Field R] [Field S] {U V : Matrix ι κ R}

omit [Fintype ι] in
theorem sum_rank [Fintype τ] (f : ι → τ → R) (g : τ → κ → R)
    (h : ∀ i j, U i j = ∑ u, f i u * g u j) : U.rank ≤ Fintype.card τ := by
  have e : U = Matrix.of f * Matrix.of g := by
    ext i j
    exact h i j
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem factors (U : Matrix ι κ R) :
    ∃ f : ι → Fin U.rank → R, ∃ g : Fin U.rank → κ → R,
      ∀ i j, U i j = ∑ u, f i u * g u j := by
  let W := Submodule.span R (range U.col)
  let b : Module.Basis (Fin U.rank) R W :=
    (Module.finBasis R W).reindex (finCongr U.rank_eq_finrank_span_cols.symm)
  let v : κ → W := fun j => ⟨U.col j,Submodule.subset_span (mem_range_self _)⟩
  refine ⟨fun i u => (b u).val i,fun u j => b.repr (v j) u,fun i j => ?_⟩
  have e := congrArg (fun w : W => w.val i) (b.sum_repr (v j))
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul] at e
  exact e.symm.trans (Finset.sum_congr rfl fun u _ => mul_comm _ _)

theorem mapped (p : R →+* S) (U : Matrix ι κ R) : (U.map p).rank ≤ U.rank := by
  obtain ⟨f,g,h⟩ := factors U
  refine le_trans (sum_rank (fun i u => p (f i u)) (fun u j => p (g u j)) ?_) (Fintype.card_fin _).le
  intro i j
  rw [Matrix.map_apply,h,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul _ _ _

theorem scale_le (x : R) (U : Matrix ι κ R) : (x • U).rank ≤ U.rank := by
  obtain ⟨f,g,h⟩ := factors U
  refine le_trans (sum_rank (fun i u => x * f i u) g ?_) (Fintype.card_fin _).le
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem scale_eq {x : R} (u : x ≠ 0) (U : Matrix ι κ R) : (x • U).rank = U.rank :=
  le_antisymm (scale_le x U) (by simpa [u] using scale_le x⁻¹ (x • U))

theorem hadamard_rank (U V : Matrix ι κ R) : (U ⊙ V).rank ≤ U.rank * V.rank := by
  obtain ⟨f,g,h⟩ := factors U
  obtain ⟨f',g',h'⟩ := factors V
  refine le_trans (sum_rank (τ:=Fin U.rank × Fin V.rank)
    (fun i u => f i u.1 * f' i u.2) (fun u j => g u.1 j * g' u.2 j) ?_)
    (by simp)
  intro i j
  rw [hadamard_apply,h,h',Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem rank_preserved (Z : Matrix ι κ A) (p : A →+* S) : (Z.map p).rank = Z.rank := by
  obtain ⟨f,g,e⟩ := full_minor Z
  have k : IsUnit ((Z.map p).submatrix f g).det := by
    have v : ((Z.map p).submatrix f g).det = p (Z.submatrix f g).det :=
      (RingHom.map_det p _).symm
    rw [v]
    exact (isUnit_iff_ne_zero.mpr e).map p
  have t := (Z.map p).rank_submatrix_le f g
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr k),Fintype.card_fin] at t
  exact le_antisymm (mapped p Z) t

theorem conjugate_rank (Z : Matrix ι κ A) (g : G) : (conjugate Z g).rank = Z.rank :=
  rank_preserved Z (included g).toRingHom

end Estimate

end Kummer
end FeedbackProof
end
