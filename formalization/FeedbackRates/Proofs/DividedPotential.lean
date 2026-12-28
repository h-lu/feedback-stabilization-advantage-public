module

public import FeedbackRates.Proofs.DividedEstimates

/-!
# A telescoping bound independent of the moment order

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

def paidPower (G n p : ℕ) := if G < p then n/p else 0

def potential (G : ℕ) (p : ℕ) : ℝ := 8*√(min (p:ℝ) G) - 8/√(p:ℝ)

theorem steps (h : 2 ≤ p) (G : ℕ) :
    0 ≤ potential G p - potential G (p-1) := by
  have a : 0 < (p:ℝ)-1 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast h
    linarith
  have b : (p:ℝ)-1 ≤ p := by linarith
  have y := Real.sqrt_le_sqrt (min_le_min_left (G:ℝ) b)
  rw [min_comm,min_comm (G:ℝ)] at y
  rw [potential,potential,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  linarith [div_le_div_of_nonneg_left (show (0:ℝ) ≤ 8 by norm_num) (Real.sqrt_pos.mpr a)
    (Real.sqrt_le_sqrt b)]

theorem prime_price (hp : p.Prime) (n G : ℕ) :
    ((n.factorial.factorization p:ℝ) - paidPower G n p)*log p ≤
      n*(potential G p - potential G (p-1)) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have a : 0 < (p:ℝ)-1 := by linarith
  have b : (p:ℝ)-1 ≤ p := by linarith
  have z := Real.log_nonneg (show (1:ℝ) ≤ p by linarith)
  obtain ⟨u,v⟩ := interval h
  rw [potential,potential,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  by_cases q : G < p
  · rw [paidPower,ite_eq_left q,first hp,Nat.cast_add,add_sub_cancel_left]
    have x : ((n/p:ℕ):ℝ) ≤ (n:ℝ)/p := by
      apply (le_div_iff₀ (by linarith : 0 < (p:ℝ))).mpr
      exact_mod_cast Nat.div_mul_le_self n p
    refine (mul_le_mul_of_nonneg_right ((multiple hp _).trans
      (div_le_div_of_nonneg_right x a.le)) z).trans ?_
    rw [div_div,div_mul_eq_mul_div,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have y := Real.sqrt_le_sqrt (min_le_min_right (G:ℝ) b)
    linarith
  rw [paidPower,ite_eq_right q,Nat.cast_zero,sub_zero]
  have g : (p:ℝ) ≤ G := by exact_mod_cast le_of_not_gt q
  rw [min_eq_left g,min_eq_left (b.trans g)]
  refine (mul_le_mul_of_nonneg_right (multiple hp _) z).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [div_le_div_of_nonneg_left (show (0:ℝ) ≤ 8 by norm_num) (Real.sqrt_pos.mpr a)
    (Real.sqrt_le_sqrt b)]

theorem telescoping (s : Finset ℕ) (h : ∀ p ∈ s, 2 ≤ p) (G : ℕ) :
    ∑ p ∈ s, (potential G p - potential G (p-1)) ≤ 8*√(G:ℝ)+8 := by
  let N := s.sup id + 2
  have n : 2 ≤ N := by unfold N; omega
  have u : s ⊆ Finset.Ico 2 N := by
    intro p m
    have b : p ≤ s.sup id := Finset.le_sup (f:=id) m
    exact Finset.mem_Ico.mpr ⟨h p m,by unfold N; omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg u
    (fun p i _ => steps (Finset.mem_Ico.mp i).1 G)).trans ?_
  have a := Finset.sum_Ico_sub (fun p => potential G (p-1)) n
  simp only [Nat.add_sub_cancel] at a
  rw [a,potential,potential]
  simp only [Nat.reduceSub,Nat.cast_one,Real.sqrt_one,div_one]
  have q : 0 ≤ 8/√((N-1:ℕ):ℝ) := by positivity
  linarith [Real.sqrt_nonneg (min 1 (G:ℝ)),
    Real.sqrt_le_sqrt (min_le_right ((N-1:ℕ):ℝ) (G:ℝ))]
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
