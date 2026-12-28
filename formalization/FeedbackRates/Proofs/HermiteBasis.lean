module

public import FeedbackRates.Proofs.HermiteFractions

/-!
# A basis over the field of rational functions at a real parameter

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}
open IntermediateField Module
variable {S : IntermediateField (base x) ℝ} (b : Basis (Fiber r) (base x) S)

theorem include_x (x : ℝ) : x ∈ base x := mem_adjoin_simple_self ℚ x

def at_base (x : ℝ) (p : ℤ[X]) : base x := aeval (⟨x, include_x x⟩ : base x) p

theorem at_base_eq (x : ℝ) (p : ℤ[X]) : (at_base x p : ℝ) = aeval x p :=
  (aeval_algebraMap_apply ℝ (⟨x, include_x x⟩ : base x) p).symm

theorem at_complex (x : ℝ) (p : ℤ[X]) : aeval (x:ℂ) p = (↑(aeval x p):ℂ) :=
  aeval_algebraMap_apply ℂ x p

theorem coord_zero (a : Transcendental ℚ x)
    (p : Fiber r → ℤ[X]) (e : ∑ i, (b i:ℝ) * aeval x (p i) = 0) :
    ∀ i, p i = 0 := by
  have h : ∑ i, (at_base x (p i)) • b i = 0 := by
    apply Subtype.ext
    rw [IntermediateField.coe_sum,IntermediateField.coe_zero]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
    rw [IntermediateField.coe_smul,Algebra.smul_def,IntermediateField.algebraMap_apply,
      at_base_eq,mul_comm]
  have t : Transcendental ℤ x := a.restrictScalars (algebraMap ℤ ℚ).injective_int
  intro i
  have u := Fintype.linearIndependent_iff.mp b.linearIndependent _ h i
  apply transcendental_iff.mp t
  rw [← at_base_eq,u,IntermediateField.coe_zero]

theorem first_ne : (b 0:ℝ) ≠ 0 :=
  fun e => b.ne_zero 0 (Subtype.ext e)

def ofBasis (a : Transcendental ℚ x) : Frame r x where
  w i := ((b i:ℝ)/(b 0:ℝ):ℝ)
  unit := by rw [div_self (first_ne b),Complex.ofReal_one]
  free p h := by
    apply coord_zero b a
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,Complex.ofReal_sum]
    have u := congrArg (fun t : ℂ => t * ((b 0:ℝ):ℂ)) h
    simp only [at_complex,Finset.sum_mul,zero_mul] at u
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) u
    rw [Complex.ofReal_mul,Complex.ofReal_div]
    have d : ((b 0:ℝ):ℂ) ≠ 0 := by exact_mod_cast first_ne b
    field_simp
end Hermite
end LogMatrix
end FeedbackProof
end
