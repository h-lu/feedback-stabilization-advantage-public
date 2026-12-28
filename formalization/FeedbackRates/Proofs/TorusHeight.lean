module

public import FeedbackRates.Proofs.TorusStrength

/-!
# An obstruction at each finite extension of bounded degree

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

theorem no_small (f : small_fraction z b Z) (ph : φ z = b*β)
    (degree : Fintype.card (K →ₐ[ℚ] ℂ) < J)
    (dp : 0 < δ) (v : denominator δ α x y)
    (w : Window δ R U ξ D N L H) (r : 2 ≤ R)
    (cost : Z^L ≤ exp H) (c : Index D → ℝ)
    (a : ∀ i, Zval (c i)) (bound : ∀ i, |c i| ≤ exp H)
    (i j : Index N) (k : ℕ) (kl : k < L)
    (u : ∀ l : Index D, exp (frequency α l*(form ![x,y] i+form ![x,y] j)) ≤ exp H)
    (g : mixed c α β k (form ![x,y] i+form ![x,y] j) ≠ 0)
    (low : |mixed c α β k (form ![x,y] i+form ![x,y] j)| ≤ exp (-(13*(J*H)))) :
    False := by
  have bh := f.2.1
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast bh
  have z1 := b1.trans f.2.2.1
  have pb := w.pos
  have pd := w.dk
  obtain ⟨m,mh,mv⟩ := algebraic_mixed c i j k v dp bh φ z pb w.cost a bound u
  rw [ph,mul_div_cancel_left₀ _ (by positivity : (b:ℝ) ≠ 0)] at mv
  have nz : φ (∑ t, (m t:K)*directionK z b t ^ k) ≠ 0 := by
    rw [mv]
    exact mul_ne_zero (by positivity) g
  have num : (Fintype.card (Index D):ℝ) ≤ exp (2*H) := by
    rw [card_index,Nat.cast_pow]
    exact w.count.trans (Real.exp_le_exp.mpr (by linarith))
  have pk : (2*Z*D)^k ≤ exp (2*H) := by
    have t : (2:ℝ)*Z*D ≤ R*D*Z := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r (by positivity)) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) t k).trans ?_
    have k1 := one_le_mul_of_one_le_of_one_le (show 1 ≤ R by linarith) pd
    apply (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le k1 z1) kl.le).trans
    rw [mul_pow,two_mul,Real.exp_add]
    exact mul_le_mul w.power cost (by positivity) (by positivity)
  have h := norm_one_place φ nz (IsIntegral.sum _ fun t _ =>
    (isIntegral_intCast _).mul ((integralK f.1 b t).pow k))
      (Real.one_le_exp_iff.mpr (by positivity)) (bounded_sum num (conjK f) pk mh)
  have kb : (b:ℝ)^k ≤ exp H := (pow_le_pow_left₀ (by positivity) f.2.2.1 k).trans
    ((pow_le_pow_right₀ z1 kl.le).trans cost)
  have hc := mul_le_mul kb (pow_le_pow_left₀ (by positivity) w.cost 2)
    (by positivity) (Real.exp_pos _).le
  rw [mv,abs_mul,abs_of_pos (by positivity : 0 < (b:ℝ)^k*(δ^(D*N))^2),← Real.exp_nat_mul] at h
  have X := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul hc low (abs_nonneg _)
    (by positivity)) (by positivity))
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff] at X
  have hj : (Fintype.card (K →ₐ[ℚ] ℂ):ℝ) < J := by exact_mod_cast degree
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  nlinarith [mul_lt_mul_of_pos_right hj (show 0 < H by linarith)]

end Torus
end FeedbackProof
end
