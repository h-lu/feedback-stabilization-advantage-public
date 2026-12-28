module

public import FeedbackRates.Proofs.RootControl

/-!
# Distance to a real root of bounded degree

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

theorem real_distance (i : Torus.separated α) (D : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : ℤ[X], p ≠ 0 → p.natDegree ≤ D →
      ∀ {H : ℝ}, bounded p H → ∀ {x : ℝ}, aeval x p = 0 →
        exp (-(M*(1+log (4*H^2)))) < |α-x| := by
  obtain ⟨M,t,g⟩ := i D
  refine ⟨M,t,?_⟩
  intro p n d H h x r
  let E := ℚ⟮x⟯
  let : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional (root_integral_over_Q n r)
  let u : E := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have e : aeval u p = 0 := by
    apply E.val.injective
    rw [map_zero]
    change (E.val.restrictScalars ℤ) (aeval u p) = 0
    rw [← aeval_algHom_apply]
    exact r
  let f (σ : E →ₐ[ℚ] ℂ) : rootChoices p := ⟨_,root_choice n e σ⟩
  have k : Function.Injective f := by
    intro σ τ w
    apply IntermediateField.adjoin_algHom_ext
    intro y l
    obtain rfl := mem_singleton_iff.mp l
    exact congrArg Subtype.val w
  have m : Fintype.card (E →ₐ[ℚ] ℂ) ≤ D := by
    apply (Fintype.card_le_of_injective f k).trans
    rw [Fintype.card_coe]
    exact (root_card p).trans d
  have b := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr n)
  have l := h p.natDegree
  change |(p.leadingCoeff:ℝ)| ≤ H at l
  have l1 := (leading_lower n).trans l
  have v := g E.val m (Z:=4*H^2) (b:=p.leadingCoeff.natAbs)
    (z:= (p.leadingCoeff.natAbs:E)*u) ⟨integral_root e,b,by rw [lead_abs]; nlinarith,
      fun σ => (scaled_bound n h e σ).trans (by nlinarith)⟩
  rw [map_mul,map_natCast,mul_div_cancel_left₀ _ (by positivity)] at v
  exact v

end LogMatrix
end FeedbackProof
end
