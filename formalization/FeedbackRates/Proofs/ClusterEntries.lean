module

public import FeedbackRates.Proofs.ClusterLower
public import FeedbackRates.Proofs.PacketMinors

/-!
# Polynomial matrices on a disk and their exact rank at any point

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Matrix Level
open Kummer.Estimate (approximates expense)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {r : ℝ} {l : Level} {T : Matrix ι κ ℤ[X]}

def value (T : Matrix ι κ ℤ[X]) (z : ℂ) : Matrix ι κ ℂ := T.map (aeval z)

omit [Fintype ι] [Fintype κ] in
theorem value_apply (T : Matrix ι κ ℤ[X]) (z : ℂ) (i j) :
    value T z i j = (overC (T i j)).eval z := by
  rw [overC,eval_map]
  rfl

theorem value_det (T : Matrix ι ι ℤ[X]) (z : ℂ) [DecidableEq ι] :
    (overC T.det).eval z = (value T z).det := by
  rw [overC,eval_map]
  exact RingHom.map_det (aeval z).toRingHom T

theorem det_degree [DecidableEq ι] (Z : Matrix ι ι ℤ[X]) (g : ∀ i j, (Z i j).natDegree ≤ D) :
    Z.det.natDegree ≤ Fintype.card ι * D := by
  rw [det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_mul_le).trans ?_
  rw [natDegree_intCast,zero_add]
  exact (natDegree_prod_le _ _).trans (by simpa using
    (Finset.sum_le_card_nsmul (Finset.univ : Finset ι)
      (fun i => (Z (σ i) i).natDegree) D (fun _ _ => g _ _)))

theorem select_rows {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : ι → V) (h : n = Module.finrank ℂ (Submodule.span ℂ (range f))) :
    ∃ u : Fin n → ι, LinearIndependent ℂ (f ∘ u) := by
  obtain ⟨τ,p,k,m,y⟩ := exists_linearIndependent' ℂ f
  let : Fintype τ := Fintype.ofInjective p k
  rw [← m,finrank_span_eq_card y] at h
  let e := (Fintype.equivFinOfCardEq h.symm).symm
  exact ⟨p ∘ e,y.comp _ e.injective⟩

theorem square (W : Matrix ι κ ℂ) :
    ∃ i : Fin W.rank → ι, ∃ j : Fin W.rank → κ, (W.submatrix i j).det ≠ 0 := by
  obtain ⟨u,r⟩ := select_rows W.row W.rank_eq_finrank_span_row
  let Z := W.submatrix u id
  have k : W.rank = Z.rank := by
    rw [rank_eq_finrank_span_row Z]
    change W.rank = Module.finrank ℂ (Submodule.span ℂ (range (W.row ∘ u)))
    rw [finrank_span_eq_card r,Fintype.card_fin]
  obtain ⟨v,g⟩ := select_rows Z.col (k.trans Z.rank_eq_finrank_span_cols)
  have a : LinearIndependent ℂ (W.submatrix u v).col := g
  exact ⟨u,v,((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp a)).ne_zero⟩

theorem nonzero_minor (T : Matrix ι κ ℤ[X]) (z : ℂ) :
    ∃ i : Fin (value T z).rank → ι, ∃ j : Fin (value T z).rank → κ, (T.submatrix i j).det ≠ 0 := by
  obtain ⟨u,v,h⟩ := square (value T z)
  refine ⟨u,v,fun g => h ?_⟩
  change (value (T.submatrix u v) z).det = 0
  rw [← value_det,g,overC,Polynomial.map_zero,eval_zero]

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
