module

public import FeedbackRates.Proofs.LogAlternatives
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The field of algebraic numbers and conjugation of positive radicals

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

abbrev A := ↥(algebraicClosure ℚ ℂ)
abbrev G := A ≃ₐ[ℚ] A

def starAlg : G := (Complex.conjAe.restrictScalars ℚ).restrictNormal A

theorem star_coe (z : A) : ((starAlg z : A) : ℂ) = conj (z:ℂ) :=
  AlgEquiv.restrictNormal_apply _ _ z

theorem star_star (z : A) : starAlg (starAlg z) = z := by
  apply Subtype.ext
  rw [star_coe,star_coe,starRingEnd_self_apply]

theorem star_real {z : A} (r : (z:ℂ) = x) : starAlg z = z := by
  apply Subtype.ext
  rw [star_coe,r,Complex.conj_ofReal]

theorem star_roots {z : A} (p : 0 < n) (e : z^n = 1) : starAlg z = z⁻¹ := by
  have E : (z:ℂ)^n = 1 := by exact_mod_cast congrArg (fun a : A => (a:ℂ)) e
  have t : ‖(z:ℂ)‖ = 1 := by
    have h := congrArg norm E
    rw [norm_pow,norm_one] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one p.ne').mp (h.trans (one_pow n).symm)
  have g : z * starAlg z = 1 := by
    apply Subtype.ext
    change (z:ℂ) * (starAlg z:ℂ) = 1
    rw [star_coe,Complex.mul_conj,Complex.normSq_eq_norm_sq,t,one_pow,Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

theorem star_ratio (g : G) (z : A) (p : 0 < n) (a : z ≠ 0)
    (s : starAlg z = z) (b : ∃ q : ℚ, z^n = q) :
    starAlg (g z) = z^2 / g z := by
  obtain ⟨q,v⟩ := b
  have r : (g z/z)^n = 1 := by
    rw [div_pow,← map_pow,v,map_ratCast]
    exact div_self (by rw [← v]; positivity)
  have m := star_roots p r
  rw [map_div₀,s,inv_div] at m
  have u := (div_eq_iff a).mp m
  rw [u,div_mul_eq_mul_div,sq]

/-- A product of conjugations kills the cyclotomic character and doubles the translation. -/
def turn (g : G) : G := ((starAlg.trans g.symm).trans starAlg).trans g

theorem turn_roots (g : G) {z : A} (p : 0 < n) (e : z^n = 1) : turn g z = z := by
  have t : (g.symm z)^n = 1 := by rw [← map_pow,e,map_one]
  change g (starAlg (g.symm (starAlg z))) = z
  rw [star_roots p e,map_inv₀,map_inv₀,star_roots p t,inv_inv,AlgEquiv.apply_symm_apply]

theorem turn_radical (g : G) (z : A) (p : 0 < n) (a : z ≠ 0)
    (s : starAlg z = z) (b : ∃ q : ℚ, z^n = q) :
    turn g z = g z ^ 2 / z := by
  change g (starAlg (g.symm (starAlg z))) = _
  rw [s,star_ratio _ _ p a s b,map_div₀,map_pow,AlgEquiv.apply_symm_apply]

end Kummer
end FeedbackProof
end
