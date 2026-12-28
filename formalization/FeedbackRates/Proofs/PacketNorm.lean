module

public import FeedbackRates.Proofs.KummerMass

/-!
# A product inequality over arbitrary finite quotients of the absolute Galois group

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

theorem fixed_int (h : IsIntegral ℤ z) (p : ∀ g : G, g z = z) : ∃ a : ℤ, z = a := by
  obtain ⟨q,e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr p
  have i : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B:=A)).mp (by rwa [e])
  obtain ⟨a,r⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral i
  exact ⟨a,by rw [← e,← r,← IsScalarTower.algebraMap_apply]; simp⟩

def included (g : G) : A →ₐ[ℚ] ℂ :=
  (algebraicClosure ℚ ℂ).val.comp g.toAlgHom

theorem inc_apply (g : G) (z : A) : included g z = (g z:ℂ) := rfl

theorem fixed_on {a b : G} (p : ∀ g ∈ L, g z = z)
    (e : (a : G ⧸ L) = (b : G ⧸ L)) : a z = b z :=
  (a.symm_apply_eq.mp (p (a⁻¹ * b) (QuotientGroup.eq.mp e))).symm

variable [Fintype (G ⧸ L)]

def normProduct (L : Subgroup G) [Fintype (G ⧸ L)] (z : A) :=
  ∏ i : G ⧸ L, i.out z

theorem permuted (p : ∀ g ∈ L, g z = z) (g : G) :
    g (normProduct L z) = normProduct L z := by
  rw [normProduct,map_prod]
  apply Fintype.prod_equiv (MulAction.toPerm g)
  intro i
  change (g * i.out) z = (g • i : G ⧸ L).out z
  apply fixed_on p
  rw [QuotientGroup.out_eq']
  change g • (i.out : G ⧸ L) = g • i
  rw [QuotientGroup.out_eq']

theorem norm_product (p : ∀ g ∈ L, g z = z) (h : IsIntegral ℤ z) (u : z ≠ 0) :
    1 ≤ ∏ i : G ⧸ L, ‖included i.out z‖ := by
  have e : IsIntegral ℤ (normProduct L z) := IsIntegral.prod _ fun i _ => h.map i.out
  obtain ⟨a,r⟩ := fixed_int e (permuted p)
  have a0 : a ≠ 0 := Int.cast_ne_zero (α:=A) |>.mp (by
    rw [← r]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (map_ne_zero_iff i.out i.out.injective).mpr u))
  simp only [inc_apply,← norm_prod,← IntermediateField.coe_prod]
  change 1 ≤ ‖(normProduct L z : ℂ)‖
  rw [r]
  simpa using (show (1:ℝ) ≤ |(a:ℝ)| by exact_mod_cast Int.one_le_abs a0)

theorem sum_log (p : ∀ g ∈ L, g z = z) (h : IsIntegral ℤ z) (u : z ≠ 0) :
    0 ≤ ∑ i : G ⧸ L, log ‖included i.out z‖ := by
  have e : ∀ i : G ⧸ L, ‖included i.out z‖ ≠ 0 := fun i =>
    norm_ne_zero_iff.mpr ((map_ne_zero_iff (included i.out) (included i.out).injective).mpr u)
  rw [← Real.log_prod (fun i _ => e i)]
  exact Real.log_nonneg (norm_product p h u)

end Estimate

end Kummer
end FeedbackProof
end
