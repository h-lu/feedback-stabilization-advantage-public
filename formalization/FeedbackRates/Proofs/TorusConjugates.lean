module

public import FeedbackRates.Proofs.TorusMeasure

/-!
# Arithmetic size of mixed derivatives at all conjugate directions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

open LogMatrix
variable {H B : ℝ}

variable {δ R U ξ Z : ℝ} {J : ℕ}
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
variable {φ : K →ₐ[ℚ] ℝ} {b : ℕ} {z : K}

/-- A common house bound on the numerator and denominator of the approximant. -/
def small_fraction (z : K) (b : ℕ) (Z : ℝ) :=
  IsIntegral ℤ z ∧ 0 < b ∧ (b:ℝ) ≤ Z ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ ≤ Z

def directionK (z : K) (b : ℕ) (i : Index D) := (b:K)*i 0 + z*i 1

omit [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem integralK (p : IsIntegral ℤ z) (b : ℕ) (i : Index D) :
    IsIntegral ℤ (directionK z b i) :=
  ((isIntegral_natCast _).mul (isIntegral_natCast _)).add (p.mul (isIntegral_natCast _))

omit [FiniteDimensional ℚ K] in
theorem actualK (p : 0 < b) (φ : K →ₐ[ℚ] ℝ) (z : K) (i : Index D) :
    φ (directionK z b i) = b * frequency (φ z/b) i := by
  simp only [directionK,map_add,map_mul,map_natCast,freq_index]
  field_simp

omit [FiniteDimensional ℚ K] in
theorem conjK (f : small_fraction z b Z) (σ : K →ₐ[ℚ] ℂ) (i : Index D) :
    ‖σ (directionK z b i)‖ ≤ 2*Z*D := by
  obtain ⟨_,_,k,h⟩ := f
  rw [directionK,map_add,map_mul,map_mul,map_natCast,map_natCast,map_natCast]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast,two_mul,
    add_mul]
  exact add_le_add
    (mul_le_mul k (by exact_mod_cast (i 0).isLt.le) (by positivity) ((Nat.cast_nonneg _).trans k))
    (mul_le_mul (h σ) (by exact_mod_cast (i 1).isLt.le) (by positivity)
      ((Nat.cast_nonneg _).trans k))

omit [FiniteDimensional ℚ K] in
theorem algebraic_mixed (c : Index D → ℝ) (i j : Index N) (k : ℕ)
    (v : denominator δ α x y) (p : 0 < δ) (bh : 0 < b)
    (φ : K →ₐ[ℚ] ℝ) (z : K) (h : 1 ≤ H)
    (a : δ^(D*N) ≤ exp H) (l : ∀ r, Zval (c r)) (w : ∀ r, |c r| ≤ exp H)
    (u : ∀ r : Index D, exp (frequency α r*(form ![x,y] i+form ![x,y] j)) ≤ exp H) :
    ∃ m : Index D → ℤ, (∀ r, |(m r:ℝ)| ≤ exp (3*(2*H))) ∧
      φ (∑ r, (m r:K)*directionK z b r ^ k) =
        (b:ℝ)^k * (δ^(D*N))^2 * mixed c α (φ z/b) k (form ![x,y] i+form ![x,y] j) := by
  have t (r) : Zval (c r*((δ^(D*N))^2 *
      exp (frequency α r*(form ![x,y] i+form ![x,y] j)))) := by
    rw [mul_add,Real.exp_add,sq,mul_mul_mul_comm]
    exact (l _).mul ((v r i).mul (v r j))
  unfold Zval at t
  choose m e using t
  refine ⟨m,fun r => ?_,?_⟩
  · rw [← e,abs_mul,abs_of_pos (by positivity : 0 < (δ^(D*N))^2 * exp _)]
    refine le_trans (mul_le_mul (w r) (mul_le_mul (pow_le_pow_left₀
      (by positivity) a 2) (u r) (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [map_sum,mixed,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul,map_pow,map_intCast,← e,actualK bh,mul_pow]
  ring

end Torus
end FeedbackProof
end
