module

public import FeedbackRates.Proofs.RefinedCloseRank

/-!
# Rational lower bounds for the difference of the two tested logarithm ratios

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

def discrepancy (q : Query) :=
  table q 1 / table q 0 - table q 3 / table q 2

def threshold (C : ℕ) : ℚ := 1 / (C*4^(3*ratio C))

theorem threshold_pos (h : 8 ≤ C) : 0 < threshold C := by
  have d : 0 < C := by omega
  unfold threshold
  positivity

theorem scale_threshold (h : 8 ≤ C) : C*(threshold C:ℝ) ≤ radius C := by
  have d : 0 < (C:ℝ) := by exact_mod_cast (by omega : 0 < C)
  have e : exp (3*(ratio C:ℝ)) ≤ (4:ℝ)^(3*ratio C) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (two_bounds (3*ratio C)).1
  rw [threshold,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_ofNat,← div_div,mul_div_assoc',mul_div_cancel₀ _ d.ne',radius,Real.exp_neg,
    ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) e

theorem discrepancy_zero : discrepancy q = 0 ↔ coincident q :=
  sub_eq_zero

theorem place (h : queryData q) (b : amount q ≤ C)
    (y : |discrepancy q| ≤ (threshold C:ℝ)) :
    |defect (table q)| ≤ radius C := by
  have a : |table q 2| ≤ (C:ℝ) :=
    ((Finset.single_le_sum (f:=fun i => |table q i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ 2)).trans (charge h).2.1).trans (Nat.cast_le.mpr b)
  have d := (Real.log_pos (base_lower h 2)).ne'
  have e : defect (table q) = -(table q 2 * discrepancy q) := by
    rw [defect,discrepancy,mul_sub,mul_div_cancel₀ _ (show table q 2 ≠ 0 from d)]
    ring
  rw [e,abs_neg,abs_mul]
  exact (mul_le_mul a y (abs_nonneg _) (by positivity)).trans
    (scale_threshold ((small_number q).trans b))

theorem together (v : 8 ≤ C) (p : 0 < n) {r : κ → Query} (h : ∀ j, queryData (r j))
    (b : ∀ j, amount (r j) ≤ C) (d : ∀ j, |discrepancy (r j)| ≤ (threshold C:ℝ))
    (x : ∀ j, width (l j) ≤ 4*(C*n)) :
    4*(rowTable r l (ratio C*n)).rank ≤ 3*(ratio C*n)^4 :=
  upper_close v p rfl (covers _) (count _).le (reading h _ _)
    (fun j => weaken (charge (h j)) (Nat.cast_le.mpr (b j)))
    (fun j => (Real.log_pos (base_lower (h j) 0)).ne') (fun j => place (h j) (b j) (d j)) x

theorem close_at (v : 8 ≤ C) (p : 0 < n) {a : Grid (ratio C*n) → ℤ}
    (y : shortArray (cells _) (ratio C*n) C n a) (h : queryData q) (b : amount q ≤ C)
    (d : |discrepancy q| ≤ (threshold C:ℝ)) : agrees q a (C*n) := by
  intro l x
  rw [← Rat.cast_eq_zero (α:=ℝ),compute h]
  exact read_near v rfl (Nat.mul_pos (ratio_pos (by omega)) p) (covers _) (count _).le y
    (weaken (charge h) (Nat.cast_le.mpr b)) (Real.log_pos (base_lower h 0)).ne'
    (place h b d) x
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
