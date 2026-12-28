module

public import FeedbackRates.Proofs.DividedDimensions

/-!
# Multiplying an array by integer-valued polynomials without paying powers of the side length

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

theorem recurrence (n k : ℕ) :
    (n.choose (k+1):ℝ)*((k:ℝ)+1) = n.choose k*((n:ℝ)-k) := by
  by_cases h : k ≤ n
  · have a := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n k)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_one] using a
  rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega),Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  simp

def factor (w : ι → Cell) (c : ι → ℝ) (d : Fin 4) (k : ℕ) (i : ι) :=
  c i * ((w i d).choose k:ℝ)

theorem factor_depth (d : Fin 4) (h : depth w c (L+k) (R+k)) :
    depth w (factor w c d k) L R := by
  induction k generalizing L R with
  | zero => rw [show factor w c d 0 = c by funext i; simp [factor]]; exact h
  | succ k ih =>
    have v := ih (L:=L+1) (R:=R+1) (by
      rw [show L+1+k = L+(k+1) by omega,show R+1+k = R+(k+1) by omega]
      exact h)
    have z := direction v d
    have u := restrict v (Nat.le_succ L) (Nat.le_succ R)
    intro e m j x y
    apply mul_right_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)
    let f (i : ι) := linear (w i) x.val y.val ^ j.val
    calc
      _ = (∑ i, weight w (fun l => factor w c d k l * (w l d:ℝ)) e i * f i) -
          (∑ i, weight w (factor w c d k) e i * f i) * k := by
        rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [weight,factor,f]
        linear_combination c i * (w i 3:ℝ)^e * linear (w i) x.val y.val ^ j.val *
          recurrence (w i d) k
      _ = _ := by unfold f; rw [z e m j x y,u e m j x y]; ring

omit [Fintype ι] in
theorem factor_integral (z : ∀ i, Zval (c i)) (d : Fin 4) (k : ℕ) (i : ι) :
    Zval (factor w c d k i) := (z i).mul (Zval.nat _)

omit [Fintype ι] in
theorem factor_size (b : ∀ i, box T (w i)) (l : ∀ i, |c i| ≤ exp H)
    (d : Fin 4) (k : ℕ) (i : ι) :
    |factor w c d k i| ≤ exp (H+T) := by
  have q : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have a := (Nat.choose_le_two_pow (w i d) k).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (b i d))
  rw [factor,abs_mul,Nat.abs_cast,Real.exp_add]
  apply mul_le_mul (l i) _ (by positivity) (by positivity)
  apply le_trans (b:=(2:ℝ)^T) (by exact_mod_cast a)
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) q T
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
