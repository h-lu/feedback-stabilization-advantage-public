module

public import FeedbackRates.Proofs.ClockQuadratic

/-!
# Resolving diagonal increments and proving lower bounds on exact rank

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

theorem rank_resolved {f : Fin n → ℂ} (b : 0 ≤ B)
    (e : limitOn (diagonal f - M) B) (h : ∀ i, n*B < ‖f i‖) : M.rank = n := by
  suffices l : LinearIndependent ℂ M.col by
    rw [rank_of_isUnit _ (Matrix.linearIndependent_col_iff_isUnit.mp l),Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]
  intro u v i
  obtain ⟨j,_,p⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖)
    ⟨i,Finset.mem_univ _⟩
  by_contra a
  have r := (norm_pos_iff.mpr a).trans_le (p _ (Finset.mem_univ i))
  have z : M.mulVec u j = 0 := by
    simpa only [Matrix.mulVec,dotProduct,Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.col_apply,mul_comm] using congrFun v j
  have m : ‖(diagonal f - M).mulVec u j‖ ≤ n*(B*‖u j‖) := by
    rw [Matrix.mulVec,dotProduct]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B*‖u j‖) ?_).trans ?_)
    · intro l _
      rw [norm_mul]
      exact mul_le_mul (e _ _) (p l (Finset.mem_univ _)) (norm_nonneg _) b
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Matrix.sub_mulVec,Pi.sub_apply,z,sub_zero,Matrix.mulVec_diagonal,norm_mul,← mul_assoc] at m
  exact (mul_lt_mul_of_pos_right (h j) r).not_ge m

theorem small.detect {f : Fin n → ℂ} (b : 0 ≤ B) (e : small (diagonal f) k B)
    (h : ∀ i, n*B < ‖f i‖) : n ≤ k := by
  obtain ⟨X,r,y⟩ := e
  exact (rank_resolved (M:=X) b y h).ge.trans r

theorem rank_lower {f : Fin n → ℂ} (b : 0 ≤ B) (e : small (M - diagonal f) k B)
    (h : ∀ i, n*B < ‖f i‖) : n ≤ M.rank + k := by
  have w : small M M.rank 0 := ⟨M,le_rfl,fun i j => by simp⟩
  have q := w.sub e
  rw [sub_sub_cancel,zero_add] at q
  exact small.detect b q h

theorem split_lower {f : Fin n → ℂ} (b : 0 ≤ B) (y : 0 ≤ Y)
    (e : small (M - diagonal f) k B) (l : small M m Y)
    (h : ∀ i, n*(Y+B) < ‖f i‖) : n ≤ m + k := by
  have q := l.sub e
  rw [sub_sub_cancel] at q
  exact small.detect (add_nonneg y b) q h

end Clock

end Kummer
end FeedbackProof
end
