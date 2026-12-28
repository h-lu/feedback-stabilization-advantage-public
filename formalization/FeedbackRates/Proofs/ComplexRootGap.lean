module

public import FeedbackRates.Proofs.RealRootGap

/-!
# Separation of two distinct roots by their algebraic norms

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

open Polynomial
open scoped IntermediateField ComplexConjugate NNReal
variable {α β : ℝ} {p : ℤ[X]} {z w : ℂ}
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem root_pair (e : p ≠ 0) (d : p.natDegree ≤ D) (h : bounded p H)
    (r : aeval z p = 0) (s : aeval w p = 0) (ne : z ≠ w) :
    1 ≤ H * ‖z-w‖ * (4*H^2)^(D^2) := by
  classical
  let S := ({z,w} : Set ℂ)
  let E := IntermediateField.adjoin ℚ S
  have ri : ∀ x ∈ S, IsIntegral ℚ x := by
    intro x l
    rcases mem_insert_iff.mp l with rfl|l
    · exact root_integral_over_Q e r
    obtain rfl := mem_singleton_iff.mp l
    exact root_integral_over_Q e s
  let : Finite S := ((finite_singleton w).insert z).to_subtype
  let : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin ri
  let u : E := ⟨z,IntermediateField.subset_adjoin ℚ S (by simp [S])⟩
  let v : E := ⟨w,IntermediateField.subset_adjoin ℚ S (by simp [S])⟩
  have k (a : E) (t : aeval (E.val a) p = 0) : aeval a p = 0 := by
    apply E.val.injective
    rw [map_zero]
    change (E.val.restrictScalars ℤ) (aeval a p) = 0
    rw [← aeval_algHom_apply]
    exact t
  have f := k u r
  have g := k v s
  let F (σ : E →ₐ[ℚ] ℂ) : rootChoices p × rootChoices p :=
    (⟨_,root_choice e f σ⟩,⟨_,root_choice e g σ⟩)
  have inj : Function.Injective F := by
    intro σ τ m
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    rcases mem_insert_iff.mp hy with rfl|l
    · exact congrArg (fun t => t.1.val) m
    obtain rfl := mem_singleton_iff.mp l
    exact congrArg (fun t => t.2.val) m
  have deg : Fintype.card (E →ₐ[ℚ] ℂ) ≤ D^2 := by
    refine (Fintype.card_le_of_injective F inj).trans ?_
    rw [Fintype.card_prod,Fintype.card_coe,← sq]
    exact Nat.pow_le_pow_left ((root_card p).trans d) _
  let a : ℕ := p.leadingCoeff.natAbs
  let A : E := (a:E)*u - (a:E)*v
  have y : |(p.leadingCoeff:ℝ)| ≤ H := h _
  have b := (leading_lower e).trans y
  have n : 0 < a := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr e)
  have m : E.val A = (a:ℂ)*(z-w) := by
    dsimp only [A]
    rw [map_sub,map_mul,map_mul,map_natCast,mul_sub]
    rfl
  have hn : A ≠ 0 := by
    intro zero
    rw [zero,map_zero] at m
    exact mul_ne_zero (by exact_mod_cast n.ne' : (a:ℂ) ≠ 0) (sub_ne_zero.mpr ne) m.symm
  have lower := norm_lower hn ((integral_root f).sub (integral_root g))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ E.val),m,norm_mul,Complex.norm_natCast] at lower
  refine lower.trans (mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (by positivity))
  · exact mul_le_mul_of_nonneg_right ((lead_abs p).trans_le y) (norm_nonneg _)
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (g:=fun _ => 4*H^2)
    (fun σ _ => ?_)) ?_
  · dsimp only [A,a]
    rw [map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (scaled_bound e h f σ)
      (scaled_bound e h g σ)).trans (by nlinarith))
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (by nlinarith) (Finset.card_erase_le.trans deg)

end LogMatrix
end FeedbackProof
end
