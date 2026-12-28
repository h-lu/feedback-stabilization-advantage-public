module

public import FeedbackRates.Proofs.DividedCriterion

/-!
# Counting the first powers of small primes by a single factorial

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

theorem lower (hp : p.Prime) (b : p ≤ G) :
    G ≤ 2*p*G.factorial.factorization p := by
  have h := Nat.mod_lt G hp.pos
  have e := Nat.mod_add_div G p
  have t : p ≤ p*(G/p) := Nat.le_mul_of_pos_right _ ((Nat.div_pos b hp.pos))
  rw [first hp]
  rw [mul_add,mul_assoc]
  omega

theorem difference (hp : p.Prime) (q : 0 < G) (n : ℕ) :
    (paidPower 0 n p:ℝ) - paidPower G n p ≤
      2*n/G * G.factorial.factorization p := by
  by_cases b : G < p
  · rw [paidPower,paidPower,ite_eq_left b,ite_eq_left hp.pos,sub_self]
    positivity
  rw [paidPower,paidPower,ite_eq_right b,ite_eq_left hp.pos,Nat.cast_zero,sub_zero,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (G:ℝ))]
  have v := Nat.mul_le_mul_left (n/p) (lower hp (le_of_not_gt b))
  have m := Nat.mul_le_mul_right (2*G.factorial.factorization p) (Nat.div_mul_le_self n p)
  have d : n/p*G ≤ 2*n*G.factorial.factorization p := by
    rw [show 2*n*G.factorial.factorization p = n*(2*G.factorial.factorization p) by ring]
    exact v.trans (le_trans (le_of_eq (by ring)) m)
  exact_mod_cast d

theorem prime_log (hp : p.Prime) : 0 ≤ log p :=
  Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem all_primes (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) (G : ℕ) :
    ∑ p ∈ s, (G.factorial.factorization p:ℝ)*log p ≤ log (G.factorial:ℝ) := by
  let f (p : ℕ) := (G.factorial.factorization p:ℝ)*log p
  have d := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero G)
  rw [Nat.prod_factorization_eq_prod_primeFactors] at d
  have x : log (G.factorial:ℝ) = ∑ p ∈ G.factorial.primeFactors, f p := by
    exact (congrArg (fun m : ℕ => log (m:ℝ)) d.symm).trans
      (log_product _ (fun _ a => Nat.prime_of_mem_primeFactors a) _)
  rw [x]
  calc
    _ = ∑ p ∈ s ∩ G.factorial.primeFactors, f p := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro p v u
      have a : p ∉ G.factorial.primeFactors := fun t => u (Finset.mem_inter.mpr ⟨v,t⟩)
      have b : ¬ p ∣ G.factorial := fun e => a (Nat.mem_primeFactors.mpr
        ⟨h _ v,e,Nat.factorial_ne_zero _⟩)
      simp [f,Nat.factorization_eq_zero_of_not_dvd b]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun p v _ => mul_nonneg (by positivity) (prime_log (Nat.prime_of_mem_primeFactors v)))

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
