module

public import FeedbackRates.Proofs.ContactCriterion
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# A uniform cost for the remaining powers of each prime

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

theorem log_bound {x : ℝ} (hx : 0 < x) : log x ≤ 2*√x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

theorem interval {x : ℝ} (h : 2 ≤ x) :
    log x / (x-1) ≤ 8*(√x - √(x-1)) ∧
    log x / (x*(x-1)) ≤ 8/√(x-1) - 8/√x := by
  have s : 0 < x-1 := by linarith
  have p : 0 < x := by linarith
  have a := Real.sqrt_pos.mpr s
  have b := Real.sqrt_pos.mpr p
  have g : √(x-1) ≤ √x := Real.sqrt_le_sqrt (by linarith)
  have f : 1 = (√x + √(x-1))*(√x - √(x-1)) := by
    rw [← sq_sub_sq,Real.sq_sqrt p.le,Real.sq_sqrt s.le]
    ring
  have y : 1 ≤ 2*√x*(√x - √(x-1)) := by
    nth_rw 1 [f]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have m : log x / (x-1) ≤ 4 / √x := by
    rw [div_le_div_iff₀ s b]
    have v := mul_le_mul_of_nonneg_right (log_bound p) b.le
    rw [mul_assoc,Real.mul_self_sqrt p.le] at v
    linarith
  have l : log x / (x-1) ≤ 8*(√x - √(x-1)) := by
    refine m.trans ((div_le_iff₀ b).mpr ?_)
    linarith
  refine ⟨l,?_⟩
  rw [mul_comm x,← div_div,div_sub_div _ _ a.ne' b.ne']
  refine (div_le_div_of_nonneg_right l p.le).trans ?_
  rw [div_le_div_iff₀ p (mul_pos a b),mul_comm (√(x-1)) 8,← mul_sub]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right g b.le).trans_eq
    (Real.mul_self_sqrt p.le)) (by linarith)

theorem first (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p = n/p + (n/p).factorial.factorization p := by
  let k := Nat.log p n + 1
  have d : Nat.log p (n/p) < k := (Nat.log_mono_right (Nat.div_le_self n p)).trans_lt
    (Nat.lt_succ_self _)
  rw [Nat.factorization_factorial hp (show Nat.log p n < k+1 by unfold k; omega),
    Finset.sum_eq_sum_Ico_succ_bot (show 1 < k+1 by omega),pow_one,
    ← Finset.sum_Ico_add' _ 1 k 1,Nat.factorization_factorial hp d]
  simp only [Nat.div_div_eq_div_mul,pow_succ']

theorem multiple (hp : p.Prime) (n : ℕ) :
    (n.factorial.factorization p:ℝ) ≤ n/((p:ℝ)-1) := by
  have d : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  refine (le_div_iff₀ (by linarith)).mpr ?_
  have a := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mp
    (Nat.factorization_factorial_le_div_pred hp n)
  have v := Nat.cast_le (α:=ℝ) |>.mpr a
  simpa only [Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one] using v
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
