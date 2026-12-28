module

public import FeedbackRates.Proofs.RefinedPrimes

/-!
# Logarithmic dependence on the weight assigned to the transverse degree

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

namespace Divided
variable {p G D : ℕ}

namespace Refined
open Real (sqrt)
variable {C : ℕ}

theorem sum_loss (q : 0 < G) (n : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, (((n.factorial.factorization p:ℝ) - paidPower G n p)*log p) ≤
      n*(2*log G+8) := by
  have x := fee 0 n s h
  simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_add] at x
  have e : 0 < (G:ℝ) := Nat.cast_pos.mpr q
  have u : (G.factorial:ℝ) ≤ (G:ℝ)^G := by exact_mod_cast Nat.factorial_le_pow G
  have a := (all_primes s h G).trans
    ((Real.log_le_log (by positivity) u).trans_eq (Real.log_pow (G:ℝ) G))
  have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*(n:ℝ)/G)
  rw [Finset.mul_sum] at b
  refine le_trans ?_ ((add_le_add x b).trans_eq ?_)
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have d := mul_le_mul_of_nonneg_right (difference (h p hp) q n) (prime_log (h p hp))
    linarith
  field_simp
  ring

theorem bound (q : 0 < G) (j e : ℕ) :
    (j.factorial:ℝ)*e.factorial ≤ divisor G j e * exp (((j:ℝ)+e)*(2*log G+8)) := by
  let s := baseFactors j e
  have a : ∀ p ∈ s, p.Prime := fun p u => Nat.prime_of_mem_primeFactors u
  have y : j.factorial * e.factorial =
      ∏ p ∈ s, p^(j.factorial.factorization p + e.factorial.factorization p) := by
    have d := (Nat.prod_factorization_pow_eq_self
      (mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero e))).symm
    rw [Nat.prod_factorization_eq_prod_primeFactors,
      Nat.factorization_mul (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero e)] at d
    exact d
  have v := divisor_pos G j e
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    ← Nat.cast_mul,y,log_product s a,divisor,log_product _ a,← sub_le_iff_le_add',
    ← Finset.sum_sub_distrib,add_mul]
  refine le_trans ?_ (add_le_add (sum_loss q j s a) (sum_loss q e s a))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by push_cast; exact le_of_eq (by ring)

theorem scaled (q : 0 < G) (j e T : ℕ) :
    ((4:ℝ)*T)^j * (T:ℝ)^e ≤ divisor G j e *
      exp (5*(T:ℝ)+((j:ℝ)+e)*(2*log G+8)) := by
  have k := (div_le_iff₀ (by positivity : 0 < (j.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (4*T) (by positivity) j)
  have l := (div_le_iff₀ (by positivity : 0 < (e.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp T (by positivity) e)
  apply (mul_le_mul k l (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_left (bound q j e) (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add]
  congr 3
  ring

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
