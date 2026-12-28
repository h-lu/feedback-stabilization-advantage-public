module

public import FeedbackRates.Proofs.SixGapPromise
public import FeedbackRates.Proofs.RefinedCriterion

/-!
# Comparison of precision intervals for the two logarithm tests

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

open LogMatrix.Patch.Contact.Divided
open Eff LogTest
variable {Q : Query} {f : Query → ℕ} {i j : Fin 4}
open Refined
variable {F : ℕ × Query → ℕ} {K : ℕ}

def widen (N : ℕ) := 2^16 * N^2

theorem increase (h : 1 ≤ N) : N ≤ widen N :=
  (show N ≤ N^2 by simpa using Nat.pow_le_pow_right h (show 1 ≤ 2 by decide)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem inner (h : 1 ≤ N) :
    (threshold (widen N):ℝ) ≤ cut N := by
  have a : 2^102*N^6 ≤ 3*ratio (widen N) := by
    calc
      _ ≤ 2^102*N^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))
      _ = 2^38*(widen N)^4 := by unfold widen; ring
      _ ≤ ratio (widen N) := Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ (digits_positive _))
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have v : (1:ℚ) ≤ widen N := by exact_mod_cast h.trans (increase h)
  apply Rat.cast_le.mpr
  unfold threshold cut
  exact one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ (by norm_num) a).trans (le_mul_of_one_le_left (by positivity) v))

def raiseBudget (F : ℕ × Query → ℕ) (z : ℕ × Query) := widen (Refined.scale F z.1 z.2)

theorem raise_comp (c : Computable F) : Computable (raiseBudget F) := by
  have g : Computable widen := by unfold widen; fun_prop
  exact g.comp (natMax (c_amount.comp Computable.snd) c)

theorem restrict_interval (u : Refined.missed (raiseBudget F) K Q)
    (a : amount Q ≤ N) (b : N ≤ Refined.scale F K Q) :
    |discrepancy Q| < cut N ∧ restricted N Q := by
  have t : 1 ≤ N := le_trans (by decide) ((small_number Q).trans a)
  have i : widen N ≤ Refined.scale (raiseBudget F) K Q := by
    apply le_trans _ (le_max_right _ _)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
  have z := (u.close (a.trans (increase t)) i).trans_le (inner t)
  exact ⟨z,all_four u.1 a u.2.2.1 z.le⟩

end Torus.SixGap
end FeedbackProof
end
