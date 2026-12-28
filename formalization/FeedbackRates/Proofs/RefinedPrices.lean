module

public import FeedbackRates.Proofs.RefinedRank

/-!
# Binary heights for the four rational bases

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

open Matrix
variable {κ : Type} {θ : κ → Fin 4 → ℝ} {l : κ → Cell}
open LogTest
variable {q : Query}

def amount (q : Query) :=
  8 + ∑ i, (digits (bases q i).num.natAbs + digits (bases q i).den)

theorem small_number (q : Query) : 8 ≤ amount q := Nat.le_add_right .. 

theorem numerator (h : queryData q) (i : Fin 4) :
    |table q i| ≤ (digits (bases q i).num.natAbs:ℝ) := by
  let r := bases q i
  have a : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.den_pos
  have b : (r:ℝ) ≤ (r.num.natAbs:ℝ) := by
    rw [Rat.cast_def]
    apply (div_le_iff₀ (by linarith : 0 < (r.den:ℝ))).mpr
    exact (le_trans (by rw [Nat.cast_natAbs,Int.cast_abs]; apply le_abs_self)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) a))
  rw [table,abs_of_pos (Real.log_pos (base_lower h i))]
  exact (Real.log_le_log (zero_lt_one.trans (base_lower h i)) b).trans (log_digits _)

theorem charge (h : queryData q) : cost (amount q) (table q) := by
  let d (i : Fin 4) : ℝ := (bases q i).den
  have p (i) : 0 < d i := Nat.cast_pos.mpr (bases q i).den_pos
  refine ⟨by positivity,?_,∏ i, d i,Finset.prod_pos (fun i _ => p i),?_,?_⟩
  · rw [amount,Nat.cast_add,Nat.cast_sum]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact Finset.sum_le_sum fun i _ => (numerator h i).trans
      (Nat.cast_le.mpr (Nat.le_add_right ..))
  · rw [← Real.log_le_iff_le_exp (Finset.prod_pos (fun i _ => p i)),
      Real.log_prod (fun i _ => (p i).ne'),amount,Nat.cast_add,Nat.cast_sum]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact Finset.sum_le_sum fun i _ => (log_digits _).trans
      (Nat.cast_le.mpr (Nat.le_add_left ..))
  intro m b v
  rw [table.eval h,power,Rat.cast_prod,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply whole_prod
  intro i _
  let r := bases q i
  have e := p i
  rw [Rat.cast_pow,Rat.cast_def,← Nat.sub_add_cancel (show b i ≤ m from v i),pow_add,mul_assoc,
    div_pow,mul_div_cancel₀ _ (pow_ne_zero _ e.ne')]
  exact ((Zval.nat _).pow _).mul ((Zval.cast _).pow _)

theorem weaken (f : cost B t) (h : B ≤ H) : cost H t := by
  obtain ⟨a,b,δ,p,v,u⟩ := f
  exact ⟨a.trans h,b.trans h,δ,p,v.trans (Real.exp_le_exp.mpr h),u⟩

theorem shape (h : queryData q) (d : coincident q) : cone (table q) := by
  have r (i : Fin 4) : 0 < table q i := Real.log_pos (base_lower h i)
  have f : table q 1 / table q 0 = table q 3 / table q 2 := d
  rw [cone,mul_comm]
  exact ((div_eq_div_iff (r 0).ne' (r 2).ne').mp f).symm
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
