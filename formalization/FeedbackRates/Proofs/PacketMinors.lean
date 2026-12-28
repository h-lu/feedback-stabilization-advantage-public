module

public import FeedbackRates.Proofs.PacketRank

/-!
# Passing to one full-rank minor in simultaneous rank comparisons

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

theorem independent_selection {V : Type} [AddCommGroup V] [Module A V]
    (v : ι → V) (e : n = Module.finrank A (Submodule.span A (range v))) :
    ∃ f : Fin n → ι, LinearIndependent A (v ∘ f) := by
  obtain ⟨τ,p,k,m,h⟩ := exists_linearIndependent' A v
  let : Fintype τ := Fintype.ofInjective p k
  rw [← m,finrank_span_eq_card h] at e
  let a := (Fintype.equivFinOfCardEq e.symm).symm
  exact ⟨p ∘ a,h.comp _ a.injective⟩

theorem full_minor (Z : Matrix ι κ A) :
    ∃ r : Fin Z.rank → ι, ∃ c : Fin Z.rank → κ, (Z.submatrix r c).det ≠ 0 := by
  obtain ⟨r,b⟩ := independent_selection Z.row Z.rank_eq_finrank_span_row
  let V := Z.submatrix r id
  have l : Z.rank = V.rank := by
    rw [rank_eq_finrank_span_row V]
    change Z.rank = Module.finrank A (Submodule.span A (range (Z.row ∘ r)))
    rw [finrank_span_eq_card b,Fintype.card_fin]
  obtain ⟨c,h⟩ := independent_selection V.col (l.trans V.rank_eq_finrank_span_cols)
  have u : LinearIndependent A (Z.submatrix r c).col := h
  exact ⟨r,c,((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp u)).ne_zero⟩

def conjugate (Z : Matrix ι κ A) (g : G) : Matrix ι κ ℂ := Z.map (included g)

def approximates (M : Matrix ι κ ℂ) (B K : ℝ) (n : ℕ) : Prop :=
  ∃ X E : Matrix ι κ ℂ, M = X+E ∧ X.rank ≤ n ∧
    (∀ i j, ‖X i j‖ ≤ exp B) ∧ ∀ i j, ‖E i j‖ ≤ exp (B-K)

omit [Fintype ι] in
theorem minor_defect {m : ℕ} (r : Fin m → ι) (c : Fin m → κ)
    (h : approximates M B K n) (w : n+d ≤ m) : defect (M.submatrix r c) B K d := by
  obtain ⟨X,E,rfl,p,a,b⟩ := h
  exact ⟨X.submatrix r c,E.submatrix r c,rfl,
    (Nat.add_le_add_right ((X.rank_submatrix_le r c).trans p) d).trans
      (by simpa using w),fun _ _ => a _ _,fun _ _ => b _ _⟩

theorem rank_loss [H.FiniteIndex] (a : G ⧸ H)
    (e : ∀ i j, IsIntegral ℤ (Z i j))
    (large : ∀ g i j, ‖conjugate Z g i j‖ ≤ exp B) (p : 0 ≤ K) (b : 0 ≤ B)
    (low : ∀ g : G, (g : G ⧸ H) = a → approximates (conjugate Z g) B K n) :
    ((Z.rank:ℝ) - n)*K ≤ H.index * expense Z.rank B := by
  rcases le_total Z.rank n with l|l
  · have k : 0 ≤ log (2*((Z.rank:ℝ)+1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) Z.rank])
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast l)) p).trans
      (by unfold expense; positivity)
  obtain ⟨r,c,h⟩ := full_minor Z
  have j := packet_rank (Z:=Z.submatrix r c) (d:=Z.rank-n) a (fun _ _ => e _ _) h
    (fun _ _ _ => large _ _ _) p (fun g v => minor_defect r c (low g v) (by omega))
  rwa [Fintype.card_fin,Nat.cast_sub l] at j

end Estimate

end Kummer
end FeedbackProof
end
