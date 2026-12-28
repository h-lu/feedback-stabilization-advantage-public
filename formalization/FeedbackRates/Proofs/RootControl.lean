module

public import FeedbackRates.Proofs.TorusFixedDegree
public import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Height, denominator and degree of roots of integer polynomials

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

def bounded (p : ℤ[X]) (H : ℝ) := ∀ i, |(p.coeff i:ℝ)| ≤ H

abbrev overC (p : ℤ[X]) := p.map (algebraMap ℤ ℂ)

theorem cinj : Function.Injective (algebraMap ℤ ℂ) := by
  rw [algebraMap_int_eq]
  exact Int.cast_injective

theorem lead (p : ℤ[X]) : ‖(overC p).leadingCoeff‖ = |(p.leadingCoeff:ℝ)| := by
  rw [overC,leadingCoeff_map_of_injective cinj,algebraMap_int_eq,eq_intCast,Complex.norm_intCast]

theorem leading_lower (e : p ≠ 0) : 1 ≤ |(p.leadingCoeff:ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr e)

theorem over_ne (e : p ≠ 0) : overC p ≠ 0 := by
  intro h
  have t := lead p
  rw [h,leadingCoeff_zero,norm_zero] at t
  linarith [leading_lower e]

theorem root_bound (e : p ≠ 0) (h : bounded p H) (r : aeval z p = 0) :
    ‖z‖ ≤ 2*H := by
  have v : (overC p).IsRoot z := by rwa [IsRoot.def,overC,eval_map,← aeval_def]
  have l := leading_lower e
  have y : |(p.leadingCoeff:ℝ)| ≤ H := h p.natDegree
  let R : ℝ≥0 := ⟨H,by linarith⟩
  have q : (Finset.range (overC p).natDegree).sup (fun i => ‖(overC p).coeff i‖₊) ≤ R := by
    apply Finset.sup_le
    intro i _
    rw [← NNReal.coe_le_coe]
    change ‖(overC p).coeff i‖ ≤ H
    rw [overC,coeff_map,algebraMap_int_eq,eq_intCast,Complex.norm_intCast]
    exact h i
  have k := v.norm_lt_cauchyBound (over_ne e)
  rw [cauchyBound] at k
  have g := NNReal.coe_le_coe.mpr k.le
  rw [NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,coe_nnNorm,coe_nnNorm,lead] at g
  apply g.trans
  have s := NNReal.coe_le_coe.mpr q
  exact add_le_add ((div_le_self (NNReal.coe_nonneg _) l).trans s) (l.trans y) |>.trans
    (by change H+H ≤ 2*H; linarith)

theorem integral_root {A : Type} [Field A] [CharZero A] {u : A}
    (h : aeval u p = 0) : IsIntegral ℤ ((p.leadingCoeff.natAbs:A)*u) := by
  have s := isIntegral_leadingCoeff_smul p u h
  rw [zsmul_eq_mul] at s
  rcases Int.natAbs_eq p.leadingCoeff with e|e
  · rwa [e,Int.cast_natCast] at s
  rw [e,Int.cast_neg,Int.cast_natCast,neg_mul] at s
  simpa using s.neg

theorem root_integral_over_Q {A : Type} [Field A] [CharZero A] {u : A}
    (e : p ≠ 0) (h : aeval u p = 0) : IsIntegral ℚ u :=
  isAlgebraic_iff_isIntegral.mp ((IsFractionRing.isAlgebraic_iff ℤ ℚ A).mp ⟨p,e,h⟩)

theorem conjugate_root (h : aeval z p = 0) : aeval (conj z) p = 0 := by
  let σ := Complex.conjAe.toAlgHom.restrictScalars ℤ
  change aeval (σ z) p = 0
  rw [aeval_algHom_apply,h,map_zero]

def rootChoices (p : ℤ[X]) : Finset ℂ := (overC p).roots.toFinset

theorem root_card (p : ℤ[X]) : (rootChoices p).card ≤ p.natDegree := by
  apply (Multiset.toFinset_card_le _).trans
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact natDegree_map_le

omit [FiniteDimensional ℚ K] in
theorem root_choice {u : K} (e : p ≠ 0) (h : aeval u p = 0) (φ : K →ₐ[ℚ] ℂ) :
    φ u ∈ rootChoices p := by
  have E : aeval ((φ.restrictScalars ℤ) u) p = 0 := by rw [aeval_algHom_apply,h,map_zero]
  rwa [rootChoices,Multiset.mem_toFinset,mem_roots (over_ne e),IsRoot.def,overC,eval_map,← aeval_def]

theorem lead_abs (p : ℤ[X]) : (p.leadingCoeff.natAbs:ℝ) = |(p.leadingCoeff:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

omit [FiniteDimensional ℚ K] in
theorem scaled_bound {u : K} (e : p ≠ 0) (h : bounded p H)
    (r : aeval u p = 0) (σ : K →ₐ[ℚ] ℂ) :
    ‖σ ((p.leadingCoeff.natAbs:K)*u)‖ ≤ 2*H^2 := by
  have y : |(p.leadingCoeff:ℝ)| ≤ H := h _
  have l := (leading_lower e).trans y
  have t : aeval ((σ.restrictScalars ℤ) u) p = 0 := by rw [aeval_algHom_apply,r,map_zero]
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,lead_abs]
  exact (mul_le_mul y (root_bound e h t) (norm_nonneg _) (by linarith)).trans
    (le_of_eq (by ring))

end LogMatrix
end FeedbackProof
end
