module

public import FeedbackRates.Proofs.SixGapCount

/-!
# Additive height budgets for rational points of the torus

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

variable {A M W : ℕ}

/-- An absolute logarithmic bound, including the cost of clearing the denominator. -/
def cost (N : ℕ) (x : ℝ) :=
  |x| ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ exp N ∧ Zval δ ∧ Zval (δ * exp x)

theorem cost.weaken (h : cost N x) (e : N ≤ M) : cost M x := by
  obtain ⟨s,δ,p,r,z,a⟩ := h
  exact ⟨s.trans (Nat.cast_le.mpr e),δ,p,r.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr e)),z,a⟩

theorem cost.zero (N : ℕ) : cost N 0 :=
  ⟨by simp,1,one_pos,Real.one_le_exp_iff.mpr (by positivity),Zval.one,by simp⟩

theorem cost.add (a : cost N x) (b : cost M y) : cost (N+M) (x+y) := by
  obtain ⟨s,δ,p,u,i,k⟩ := a
  obtain ⟨r,ε,l,v,j,m⟩ := b
  refine ⟨(abs_add_le _ _).trans ((add_le_add s r).trans_eq (Nat.cast_add _ _).symm),δ*ε,
    mul_pos p l,?_,i.mul j,?_⟩
  · rw [Nat.cast_add,Real.exp_add]
    exact mul_le_mul u v l.le (Real.exp_pos _).le
  rw [Real.exp_add, mul_mul_mul_comm]
  exact k.mul m

theorem cost.times (a : cost N x) (n : ℕ) : cost (n*N) (n*x) := by
  obtain ⟨s,δ,p,u,i,k⟩ := a
  refine ⟨?_,δ^n,pow_pos p n,?_,i.pow _,?_⟩
  · rw [abs_mul,Nat.abs_cast,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left s (by positivity)
  · rw [Nat.cast_mul, Real.exp_nat_mul]
    exact pow_le_pow_left₀ p.le u n
  rw [Real.exp_nat_mul, ← mul_pow]
  exact k.pow _

theorem cost.multiple (a : cost N x) (D : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ exp (D * (N:ℝ)) ∧ Zval d ∧
      ∀ j : ℕ, j ≤ D → Zval (d * exp (j*x)) := by
  obtain ⟨_,δ,p,u,i,k⟩ := a
  refine ⟨δ^D,pow_pos p _,?_,i.pow _,fun j h => ?_⟩
  · rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ p.le u _
  rw [Real.exp_nat_mul,← Nat.sub_add_cancel h,pow_add,mul_assoc,← mul_pow]
  exact (i.pow _).mul (k.pow _)

theorem cost.pair (s : cost N x) (t : cost N y) (D : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ exp (2*D*(N:ℝ)) ∧ Zval d ∧
      ∀ a : Power, (∀ i, a i ≤ D) → Zval (d * exp (read a x y)) := by
  obtain ⟨d,p,h,u,v⟩ := s.multiple D
  obtain ⟨e,q,g,w,l⟩ := t.multiple D
  refine ⟨d*e,mul_pos p q,?_,u.mul w,fun a i => ?_⟩
  · rw [mul_assoc, two_mul, Real.exp_add]
    exact mul_le_mul h g q.le (Real.exp_pos _).le
  rw [read,Real.exp_add,mul_mul_mul_comm]
  exact (v _ (i 0)).mul (l _ (i 1))

theorem cost.read_le (s : cost N x) (t : cost N y) (a : Power)
    (h : ∀ i, a i ≤ D) : read a x y ≤ 2*D*(N:ℝ) := by
  have e (i) : (a i:ℝ) ≤ D := by exact_mod_cast h i
  rw [read, mul_assoc 2, two_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans s.1) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (e _) (by positivity))
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans t.1) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (e _) (by positivity))

end Torus.SixGap
end FeedbackProof
end
