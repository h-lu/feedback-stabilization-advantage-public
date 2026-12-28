module

public import FeedbackRates.Proofs.ContactBinomial

/-!
# Small Taylor coefficients through a prescribed transverse order

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


open Spectrum
variable {z : ℂ}

theorem term_bound (b : |mixed w a u j r α| ≤ exp W)
    (h : r < R → |mixed w a u j r α| ≤ exp (W-E))
    (v : 0 ≤ ρ) (m : E ≤ R * ρ) (d : ‖z-α‖ ≤ exp (-ρ)) :
    ‖(mixed w a u j r α:ℂ) * (z-α)^r‖ ≤ exp (W-E) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  by_cases g : r < R
  · exact (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (d.trans (Real.exp_le_one_iff.mpr (by linarith))))).trans (h g)
  apply (mul_le_mul b (pow_le_pow_left₀ (norm_nonneg _) d _) (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [m,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp g)) v]

theorem disk_bound (b : ∀ r ≤ j, |mixed w a u j r α| ≤ exp W)
    (h : ∀ r ≤ j, r < R → |mixed w a u j r α| ≤ exp (W-E))
    (v : 0 ≤ ρ) (m : E ≤ R * ρ) (d : ‖z-α‖ ≤ exp (-ρ)) :
    ‖(overC (polynomial w a u j)).eval z‖ ≤ exp (W+2*j-E) := by
  rw [eval_complex w a u j α z]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ Finset.range (j+1), exp (W-E)*2^j := by
       refine Finset.sum_le_sum fun r k => ?_
       rw [norm_mul,Complex.norm_natCast]
       have y : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp k)
       exact mul_le_mul (term_bound (b r y) (h r y) v m d)
         (by exact_mod_cast Nat.choose_le_two_pow j r) (by positivity) (by positivity)
    _ ≤ _ := by
       rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
       have l : (2:ℝ)^j ≤ exp j := by
         have a : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
         exact (pow_le_pow_left₀ (by norm_num) a j).trans_eq (by rw [← Real.exp_nat_mul,mul_one])
       apply (mul_le_mul (Real.add_one_le_exp j)
         (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le) (by positivity) (by positivity)).trans
       rw [← Real.exp_add,← Real.exp_add]
       exact le_of_eq (by ring_nf)

end Contact
end LogMatrix.Patch
end FeedbackProof
end
