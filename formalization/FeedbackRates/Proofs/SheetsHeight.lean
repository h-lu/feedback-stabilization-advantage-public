module

public import FeedbackRates.Proofs.SheetsReadout

/-!
# Paying for a transformed table using just integer digit counts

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

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

open LogMatrix.Patch.Contact
open Contact.Divided
open Contact.Divided.Refined (ratio ratio_pos digits_positive digits_one)
variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}

def charge (q : ρ → ℚ) :=
  ∑ i, (Refined.digits (q i).num.natAbs + Refined.digits (q i).den)

theorem single {a : ℚ} (h : exp x = a) :
    |x| ≤ ((Refined.digits a.num.natAbs + Refined.digits a.den:ℕ):ℝ) := by
  have p : 0 < a := Rat.cast_pos (K:=ℝ) |>.mp (h ▸ Real.exp_pos _)
  have u := Rat.num_pos.mpr p
  have l : (a:ℝ) = (a.num.natAbs:ℝ) / a.den := by
    rw [Rat.cast_def,← Int.cast_natCast a.num.natAbs,Int.natAbs_of_nonneg u.le]
  have y : 0 < a.num.natAbs := Int.natAbs_pos.mpr u.ne'
  have z := a.den_pos
  rw [← Real.log_exp x,h,l,Real.log_div (by positivity) (by positivity),Nat.cast_add]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (Real.log_natCast_nonneg _),abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact add_le_add (Refined.log_digits _) (Refined.log_digits _)

theorem cost_of_charge (h : ∀ i, exp (f i) = q i) : Estimate.cost f (charge q) := by
  refine ⟨by positivity,q,h,?_,?_⟩
  · rw [Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (q i).den_pos.ne'),charge,Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => (Refined.log_digits _).trans
      (Nat.cast_le.mpr (Nat.le_add_left ..))
  rw [charge,Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => single (h i)

def table (E : Fin 4 → ρ → ℕ) (q : ρ → ℚ) : Fin 4 → ℚ := fun i => productAt q (E i)

def affordable (E : Fin 4 → ρ → ℕ) (q : ρ → ℚ) (N C : ℕ) : Prop :=
  N^3 * (charge (table E q)+8) ≤ C

theorem pay (a : affordable E q N C) : funded (charge (table E q)) N C := by
  unfold affordable at a
  unfold funded
  exact_mod_cast a

end Sheets
end Kummer
end FeedbackProof
end
