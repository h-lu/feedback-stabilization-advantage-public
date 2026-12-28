module

public import FeedbackRates.Proofs.HilbertHeight
public import FeedbackRates.Proofs.ClockChoice

/-!
# Matrix estimates with an exponential bound independent of the place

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

variable {M N : Matrix (Fin n) (Fin n) ℂ} {Z W : Matrix (Fin n) (Fin n) A}

theorem exp_covers (n : ℕ) : (n:ℝ) ≤ exp n := by linarith [Real.add_one_le_exp n]

theorem times_bound (n : ℕ) (x y : ℝ) :
    n*(exp (x*n)*exp (y*n)) ≤ exp ((x+y+1)*n) := by
  rw [add_mul,one_mul,add_mul,Real.exp_add,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_covers n) (by positivity)

theorem one_extra (p : 0 < n) : 2 ≤ exp n := by
  have v : (1:ℝ) ≤ n := by exact_mod_cast p
  linarith [Real.add_one_le_exp n]

theorem sum_bound (p : 0 < n) (x y : ℝ) :
    exp (x*n)+exp (y*n) ≤ exp ((max x y+1)*n) := by
  rw [add_mul,one_mul,Real.exp_add,mul_comm _ (exp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (one_extra p) (Real.exp_pos _).le)
  rw [two_mul]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem den_product (h : denominator Z B) (u : denominator W Y)
    {M : Matrix (Fin n) (Fin n) A}
    (e : ∀ i j, clears i Z → clears j W → clears (i*j) M) :
    denominator M (B+Y) := by
  obtain ⟨i,a,b,c⟩ := h
  obtain ⟨j,d,f,l⟩ := u
  refine ⟨_,Nat.mul_pos a d,?_,e _ _ c l⟩
  rw [Nat.cast_mul,Real.exp_add]
  exact mul_le_mul b f (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem priced_mul (h : controlled Z (B*n)) (u : controlled W (Y*n)) :
    controlled (Z*W) ((B+Y+1)*n) := by
  refine ⟨?_,fun g => ?_⟩
  · have v := den_product h.1 u.1 (M:=Z*W) fun _ _ => clears.mul
    rw [add_mul,one_mul,add_mul]
    obtain ⟨d,t,y,b⟩ := v
    exact ⟨d,t,y.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))),b⟩
  change limitOn _ _
  simp only [conjugate,Matrix.map_mul]
  exact (limitOn.mul (h.2 g) (u.2 g) (by positivity)).mono (times_bound n _ _)

theorem priced_sub (p : 0 < n) (b : 0 ≤ B) (y : 0 ≤ Y)
    (h : controlled Z (B*n)) (u : controlled W (Y*n)) :
    controlled (Z-W) ((B+Y+1)*n) := by
  refine ⟨?_,fun g => ?_⟩
  · have v := den_product h.1 u.1 (M:=Z-W) fun _ _ => clears.sub
    rw [add_mul,one_mul,add_mul]
    obtain ⟨d,t,y,b⟩ := v
    exact ⟨d,t,y.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))),b⟩
  change limitOn _ _
  rw [conjugate,Matrix.map_sub _ (map_sub _)]
  exact (limitOn.sub (h.2 g) (u.2 g)).mono
    ((sum_bound p B Y).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by cases le_total B Y <;> simp [*])
        (Nat.cast_nonneg _))))

end Transfer
end Kummer
end FeedbackProof
end
