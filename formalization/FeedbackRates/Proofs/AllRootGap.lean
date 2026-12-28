module

public import FeedbackRates.Proofs.ComplexRootGap

/-!
# Uniform distance to roots of arbitrary fixed degree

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

theorem conjugate_distance (α : ℝ) (z : ℂ) :
    ‖z - conj z‖ ≤ 2 * ‖(α:ℂ) - z‖ := by
  have u : ‖(α:ℂ) - conj z‖ = ‖(α:ℂ) - z‖ := by
    rw [← Complex.norm_conj ((α:ℂ) - z),map_sub,Complex.conj_ofReal]
  have w := norm_sub_le (z-(α:ℂ)) (conj z-(α:ℂ))
  rwa [sub_sub_sub_cancel_right,norm_sub_rev z (α:ℂ),norm_sub_rev (conj z) (α:ℂ),u,← two_mul] at w

theorem complex_distance (n : p ≠ 0) (d : p.natDegree ≤ D) (h : bounded p H)
    (r : aeval z p = 0) (e : conj z ≠ z) (α : ℝ) :
    exp (-(((D:ℝ)^2+1)*(1+log (4*H^2)))) ≤ ‖(α:ℂ)-z‖ := by
  have y : |(p.leadingCoeff:ℝ)| ≤ H := h _
  have b := (leading_lower n).trans y
  have g := root_pair n d h r (conjugate_root r) (Ne.symm e)
  have a := g.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (conjugate_distance α z) (by positivity : 0 ≤ H)) (by positivity))
  have l : 2*H*(4*H^2)^(D^2) ≤ exp (((D:ℝ)^2+1)*(1+log (4*H^2))) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by nlinarith : 2*H ≤ 4*H^2)
      (by positivity : 0 ≤ (4*H^2)^(D^2))) ?_
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow]
    push_cast
    nlinarith [sq_nonneg (D:ℝ)]
  rw [Real.exp_neg,← one_div,div_le_iff₀ (by positivity)]
  exact le_trans (by convert a using 1; ring : 1 ≤ ‖(α:ℂ)-z‖*(2*H*(4*H^2)^(D^2)))
    (mul_le_mul_of_nonneg_left l (norm_nonneg _))

theorem uniform_distance (i : Torus.separated α) (D : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : ℤ[X], p ≠ 0 → p.natDegree ≤ D →
      ∀ {H : ℝ}, bounded p H → ∀ {z : ℂ}, aeval z p = 0 →
        exp (-(M*(1+log (4*H^2)))) ≤ ‖(α:ℂ)-z‖ := by
  obtain ⟨M,k,c⟩ := real_distance i D
  let T := (D:ℝ)^2+1
  refine ⟨M+T,by unfold T; positivity,?_⟩
  intro p n d H h z r
  have l : 1 ≤ H := (leading_lower n).trans (h _)
  have s := Real.log_nonneg (by nlinarith : 1 ≤ 4*H^2)
  by_cases e : conj z = z
  · have w := Complex.conj_eq_iff_re.mp e
    have v : aeval z.re p = 0 := by
      let j := (IsScalarTower.toAlgHom ℤ ℝ ℂ)
      apply j.injective
      rw [map_zero]
      change j (aeval z.re p) = 0
      rw [← aeval_algHom_apply j]
      change aeval (z.re:ℂ) p = 0
      rwa [w]
    rw [← w,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply le_trans _ (c p n d h v).le
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by unfold T; positivity)) (by positivity)))
  apply le_trans _ (complex_distance n d h r e α)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left k.le) (by positivity)))

end LogMatrix
end FeedbackProof
end
