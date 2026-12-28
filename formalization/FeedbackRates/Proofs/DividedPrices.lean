module

public import FeedbackRates.Proofs.DividedExpansion

/-!
# An explicit arithmetic bound read from the four rationals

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
variable {g C : ℕ}
open LogTest
variable {a : Grid T → ℤ} {q : Query}

def budget (q : Query) := ∑ i, ((bases q i).num.natAbs + (bases q i).den)

def constant (q : Query) := 25 + 5 * budget q

theorem base_lower (h : queryData q) (i : Fin 4) : 1 < (bases q i : ℝ) := by
  exact_mod_cast query_pos h i

theorem base_upper (h : queryData q) (i : Fin 4) :
    |table q i| ≤ (↑(bases q i).num.natAbs:ℝ) := by
  let r := bases q i
  have a : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.den_pos
  have b : (r:ℝ) ≤ (r.num.natAbs:ℝ) := by
    rw [Rat.cast_def]
    apply (div_le_iff₀ (by linarith : 0 < (r.den:ℝ))).mpr
    exact (le_trans (by rw [Nat.cast_natAbs,Int.cast_abs]; apply le_abs_self)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) a))
  rw [table,abs_of_pos (Real.log_pos (base_lower h i))]
  exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans (base_lower h i))).trans
    ((sub_le_self _ zero_le_one).trans b)

theorem base_bound (h : queryData q) : cost (budget q) (table q) := by
  let d (i : Fin 4) : ℝ := (bases q i).den
  have p (i) : 0 < d i := Nat.cast_pos.mpr (bases q i).den_pos
  refine ⟨by positivity,?_,∏ i, d i,Finset.prod_pos (fun i _ => p i),?_,?_⟩
  · unfold budget
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => (base_upper h i).trans
      (Nat.cast_le.mpr (Nat.le_add_right ..))
  · rw [budget,Nat.cast_sum,Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun i _ => (p i).le)
    intro i _
    apply (Nat.cast_le.mpr (Nat.le_add_left (bases q i).den (bases q i).num.natAbs)).trans
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  intro m b v
  rw [table.eval h,power,Rat.cast_prod,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply whole_prod
  intro i _
  let r := bases q i
  have e := p i
  rw [Rat.cast_pow,Rat.cast_def,← Nat.sub_add_cancel (show b i ≤ m from v i),pow_add,mul_assoc,
    div_pow,mul_div_cancel₀ _ (pow_ne_zero _ e.ne')]
  exact ((Zval.nat _).pow _).mul ((Zval.cast _).pow _)

theorem big (h : constant q ≤ C) :
    9 ≤ C ∧ 24 + (1 + exp 1)*(budget q:ℝ) < C := by
  have v : 25 + 5 * budget q ≤ C := h
  have d : 25 + 5 * (budget q:ℝ) ≤ C := by exact_mod_cast v
  have b : exp 1 ≤ 4 := by simpa using (two_bounds 1).1
  have y := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (budget q))
  exact ⟨by omega,by linarith⟩
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
