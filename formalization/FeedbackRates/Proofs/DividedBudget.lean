module

public import FeedbackRates.Proofs.DividedPotential

/-!
# A common divisor with bounded logarithmic loss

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

open Real (sqrt)

def baseFactors (j e : ℕ) := (j.factorial * e.factorial).primeFactors

def divisor (G j e : ℕ) :=
  ∏ p ∈ baseFactors j e, p ^ (paidPower G j p + paidPower G e p)

theorem divisor_pos (G j e : ℕ) : 0 < divisor G j e :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ h =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)

theorem aggregate {z : ℤ} (h : ∀ p : ℕ, p.Prime → G < p → (p:ℤ)^(j/p+e/p) ∣ z) :
    (divisor G j e:ℤ) ∣ z := by
  rw [divisor,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro a u b v w
    exact (Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors u)
      (Nat.prime_of_mem_primeFactors v) w).isCoprime
  intro p hp
  by_cases q : G < p
  · simpa only [paidPower,q,↓reduceIte,Nat.cast_pow] using h p (Nat.prime_of_mem_primeFactors hp) q
  simp [paidPower,q]

theorem log_product (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ) :
    log ((∏ p ∈ s, p^(f p):ℕ):ℝ) = ∑ p ∈ s, (f p:ℝ)*log p := by
  rw [Nat.cast_prod,Real.log_prod (fun p u => Nat.cast_ne_zero.mpr (pow_ne_zero _ (h p u).ne_zero))]
  simp only [Nat.cast_pow,Real.log_pow]

theorem fee (G : ℕ) (n : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, (((n.factorial.factorization p:ℝ) - paidPower G n p)*log p) ≤
      n*(8*√(G:ℝ)+8) := by
  refine (Finset.sum_le_sum (fun p u => prime_price (h p u) n G)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (telescoping s (fun p u => (h p u).two_le) G) (by positivity)

theorem factorial_loss (G j e : ℕ) :
    (j.factorial:ℝ)*e.factorial ≤ divisor G j e * exp (((j:ℝ)+e)*(8*√(G:ℝ)+8)) := by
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
  refine le_trans ?_ (add_le_add (fee G j s a) (fee G e s a))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by push_cast; exact le_of_eq (by ring)

theorem magnitude (G j e T : ℕ) :
    ((4:ℝ)*T)^j * (T:ℝ)^e ≤ divisor G j e *
      exp (5*(T:ℝ)+((j:ℝ)+e)*(8*√(G:ℝ)+8)) := by
  have k := (div_le_iff₀ (by positivity : 0 < (j.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (4*T) (by positivity) j)
  have l := (div_le_iff₀ (by positivity : 0 < (e.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp T (by positivity) e)
  apply (mul_le_mul k l (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_left (factorial_loss G j e) (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add]
  congr 3
  ring
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
