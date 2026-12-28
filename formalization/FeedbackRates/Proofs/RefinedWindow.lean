module

public import FeedbackRates.Proofs.RefinedEscape

/-!
# Uniform interval of indistinguishable tests for a near coincidence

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

open Eff Computable LogTest
variable {q : Query} {u : ℚ}
variable {budgetFn : Query → ℕ} {l : Query → ℚ}
variable {f : ℕ × Query → ℕ}

theorem height_support (b : amount q ≤ C) : supported (2^C) q := by
  have g (n) (z : digits n ≤ C) : boundedFactors (2^C) n := by
    have j : n < 2^(digits n) := Nat.lt_pow_succ_log_self (by decide) n
    have r := j.trans_le (Nat.pow_le_pow_right (by decide) z)
    exact fun _ l _ _ => Nat.le_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ l) r)
  have a (i : Fin 4) : smooth (2^C) (bases q i) := by
    have h : digits (bases q i).num.natAbs + digits (bases q i).den ≤ C :=
      le_trans (Finset.single_le_sum (f:=fun j => digits (bases q j).num.natAbs +
        digits (bases q j).den) (by intros; omega) (Finset.mem_univ i))
        (le_trans (Nat.le_add_left ..) b)
    exact ⟨g _ (by omega),g _ (by omega)⟩
  exact ⟨a 0,a 2,a 1,a 3⟩

theorem not_bounded (h : ¬supported K q) :
    ∃ i p, p.Prime ∧ K < p ∧ (p ∣ (bases q i).num.natAbs ∨ p ∣ (bases q i).den) := by
  by_contra! y
  have s (i : Fin 4) : smooth K (bases q i) := by
    exact ⟨fun p _ j v => le_of_not_gt fun k => (y i p j k).1 v,
      fun p _ j v => le_of_not_gt fun k => (y i p j k).2 v⟩
  exact h ⟨s 0,s 2,s 1,s 3⟩

theorem threshold_anti (h : 8 ≤ C) (b : C ≤ D) : (threshold D:ℝ) ≤ threshold C := by
  have p : 0 < C := by omega
  have l : digits C ≤ digits D := Nat.succ_le_succ (Nat.log_mono_right b)
  have r : ratio C ≤ ratio D := Nat.mul_le_mul (Nat.mul_le_mul_left _ l)
    (Nat.pow_le_pow_left b _)
  apply Rat.cast_le.mpr
  unfold threshold
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr b)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ r)) (by positivity) (by positivity)

theorem missed.close (x : missed f K q) (h : amount q ≤ C) (b : C ≤ scale f K q) :
    |discrepancy q| < (threshold C:ℝ) :=
  x.2.2.2.trans_le (threshold_anti ((small_number q).trans h) b)

theorem missed.agrees (x : missed f K q) (h : amount q ≤ C) (b : C ≤ scale f K q)
    (p : 0 < n) {a : Grid (ratio C*n) → ℤ}
    (y : shortArray (cells _) (ratio C*n) C n a) :
    agrees q a (C*n) ∧ ¬agrees q a (ratio C*n) :=
  ⟨close_at ((small_number q).trans h) p y x.1 h (x.close h b).le,rejected x.1 y.1⟩

open Matrix

theorem missed.ranks (x : missed f K q) (h : amount q ≤ C) (b : C ≤ scale f K q)
    (p : 0 < n) {κ : Type} {r : κ → Query} {l : κ → Cell}
    (v : ∀ j, queryData (r j)) (k : ∀ j, amount (r j) ≤ C)
    (d : ∀ j, coincident (r j) ∨ r j = q) (z : ∀ j, width (l j) ≤ 4*(C*n)) :
    4*(rowTable r l (ratio C*n)).rank ≤ 3*(ratio C*n)^4 := by
  have i := (small_number q).trans h
  refine together i p v k (fun j => ?_) z
  rcases d j with e|e
  · rw [discrepancy_zero.mpr e,abs_zero]
    exact_mod_cast (threshold_pos i).le
  rw [e]
  exact (x.close h b).le

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
