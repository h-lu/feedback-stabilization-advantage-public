module

public import FeedbackRates.Proofs.RadicalMark

/-!
# A fixed finite set controlling cyclotomic character collisions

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

theorem clear_nth_power (p : 0 < n) (k : ∃ q : ℚ, x = q) (e : Zval (x^n)) : Zval x := by
  obtain ⟨q,rfl⟩ := k
  obtain ⟨z,h⟩ := e
  have hq : q^n = (z:ℚ) := by exact_mod_cast h
  have i : IsIntegral ℤ q := IsIntegral.of_pow p (by rw [hq]; exact isIntegral_intCast _)
  obtain ⟨w,r⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral i
  exact ⟨w,by rw [← r,algebraMap_int_eq,eq_intCast,Rat.cast_intCast]⟩

theorem rational_height' (u : rationalExp x) :
    ∃ d : ℝ, 0 < d ∧ Zval d ∧ ∀ {m n : ℕ}, n ≤ m → Zval (d^m*exp (n*x)) := by
  obtain ⟨q,k⟩ := u
  have p : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨q.den,p,Zval.nat _,fun {m n} h => ?_⟩
  rw [Real.exp_nat_mul,k,Rat.cast_def,← Nat.sub_add_cancel (show n ≤ m from h),pow_add,mul_assoc,
    div_pow,mul_div_cancel₀ _ (by positivity)]
  exact ((Zval.nat _).pow _).mul ((Zval.cast _).pow _)

variable [Fintype ι]

theorem budget (a : ∀ i, rationalExp (t i)) :
    ∃ d : ℝ, 0 < d ∧ Zval d ∧ ∀ {n : ℕ} (u : ι → Fin n), Zval (d^n*exp (form t u)) := by
  choose d p z f using fun i => rational_height' (a i)
  refine ⟨∏ i, d i,Finset.prod_pos (fun i _ => p i),whole_prod fun i _ => z i,?_⟩
  intro n u
  rw [form,Real.exp_sum,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact whole_prod fun i _ => f i (u i).isLt.le

theorem change_bound (p : 0 < n) (t : ι → ℝ) (u v : ι → Fin n) :
    change t u v ≤ 4*mass t := by
  have e := (abs_le.mp (LogMatrix.radius u t)).2
  have f := (abs_le.mp (LogMatrix.radius v t)).1
  rw [change,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem clearing (a : ∀ i, rationalExp (t i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ {n : ℕ}, 0 < n → ∀ u v : ι → Fin n, rationalExp (change t u v) →
      Zval (d*exp (change t u v)) := by
  obtain ⟨b,p,z,f⟩ := budget a
  obtain ⟨c,q,w,g⟩ := budget (t:=fun i => -t i) fun i => (a i).neg
  refine ⟨(b*c)^2,by positivity,?_⟩
  intro n h u v r
  refine clear_nth_power (n:=n) h ?_ ?_
  · obtain ⟨x,e⟩ := (z.mul w).pow 2
    obtain ⟨y,k⟩ := r
    exact ⟨x*y,by push_cast; rw [e,k]⟩
  have l := g v
  have k : form (fun i => -t i) v = -form t v := by simp [form,Finset.sum_neg_distrib]
  rw [k,Real.exp_neg] at l
  have m := ((f u).mul l).pow 2
  rw [mul_pow,← Real.exp_nat_mul,change,mul_left_comm, mul_div_cancel₀ _ (by positivity),
    two_mul,Real.exp_add,Real.exp_sub,← sq,pow_right_comm (b*c) 2 n,
    mul_pow b,← mul_pow,div_eq_mul_inv,mul_mul_mul_comm (b^n) (c^n)]
  exact m

end Kummer
end FeedbackProof
end
