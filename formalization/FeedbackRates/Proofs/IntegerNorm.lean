module

public import FeedbackRates.Proofs.JetBounds
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# An integral norm lower bound at one distinguished embedding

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

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

/-- An algebraic integer different from zero has absolute norm at least one. -/
theorem norm_lower {z : K} (nz : z ≠ 0) (h : IsIntegral ℤ z) :
    1 ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ := by
  obtain ⟨w,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ h)
  have u : w ≠ 0 := by
    intro t
    rw [t,map_zero] at e
    exact (Algebra.norm_ne_zero_iff.mpr nz) e.symm
  rw [← norm_prod,← Algebra.norm_eq_prod_embeddings,← e,← IsScalarTower.algebraMap_apply,
    algebraMap_int_eq,eq_intCast,Complex.norm_intCast,← Int.cast_abs]
  exact_mod_cast Int.one_le_abs u

theorem norm_one_place (φ : K →ₐ[ℚ] ℝ) {z : K}
    (nz : φ z ≠ 0) (h : IsIntegral ℤ z) (s : 1 ≤ B)
    (b : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ ≤ B) :
    1 ≤ |φ z| * B^(Fintype.card (K →ₐ[ℚ] ℂ)) := by
  classical
  let v := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp φ
  have r : ‖v z‖ = |φ z| := Complex.norm_real _ |>.trans (Real.norm_eq_abs _)
  have g : z ≠ 0 := fun l => nz (l ▸ map_zero φ)
  have e := norm_lower g h
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),r] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans (Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => b σ))
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ s Finset.card_erase_le

theorem integral_scale {z : ℝ} (h : IsAlgebraic ℚ z) :
    ∃ w : ℤ, w ≠ 0 ∧ IsIntegral ℤ ((w:ℝ)*z) := by
  obtain ⟨w,n,k⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h).exists_integral_multiple
  exact ⟨w,n,by rwa [← zsmul_eq_mul]⟩

end LogMatrix
end FeedbackProof
end
