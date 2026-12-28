module

public import FeedbackRates.Proofs.ConeInitial

/-!
# An exponential polynomial near the point (1,1) has a nonzero moment

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

variable {α : ℝ} {c : Coef}

def moment (c : Coef) (x : ℝ) (k : ℕ) :=
  ∑ i ∈ c.coeff.support, (c.coeff i : ℝ) * wt x (-1) i ^ k

theorem moment_cont (c : Coef) (k : ℕ) : Continuous (fun x => moment c x k) := by
  simp only [moment,wt_formula]
  fun_prop

theorem eliminate (S : Finset Point) {w : Point → ℝ} (u : Function.Injective w) (f : Point → ℝ)
    (h : ∀ n : ℕ, ∑ i ∈ S, f i * w i ^ n = 0) : ∀ i ∈ S, f i = 0 := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a S ha ih =>
    have g (n : ℕ) : ∑ i ∈ S, (f i * (w i - w a)) * w i^n = 0 := by
      have l := h n
      have r := h (n+1)
      rw [Finset.sum_insert ha] at l r
      calc
        _ = (∑ i ∈ S, f i * w i^(n+1)) - (∑ i ∈ S, f i * w i^n) * w a := by
          rw [Finset.sum_mul,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        _ = 0 := by rw [pow_succ] at r; linear_combination r - w a*l
    have v (i) (b : i ∈ S) : f i = 0 :=
      (mul_eq_zero.mp (ih _ g i b)).resolve_right (sub_ne_zero.mpr
        (u.ne (fun e => ha (e ▸ b))))
    intro i e
    rcases Finset.mem_insert.mp e with rfl|j
    · have y := h 0
      rw [Finset.sum_insert ha,Finset.sum_eq_zero (fun j m => by rw [v j m,zero_mul])] at y
      simpa using y
    exact v i j

theorem exists_moment (u : Irrational α) (h : c ≠ 0) : ∃ k, moment c α k ≠ 0 := by
  by_contra! g
  have y := eliminate c.coeff.support (wt_inj u) (fun i => (c.coeff i:ℝ)) g
  apply h
  apply coeff_injective
  ext i
  by_cases e : i ∈ c.coeff.support
  · exact Rat.cast_eq_zero.mp (y i e)
  exact Finsupp.notMem_support_iff.mp e

def momentPoly (c : Coef) (k : ℕ) : Polynomial ℝ :=
  ∑ i ∈ c.coeff.support, Polynomial.C (c.coeff i : ℝ) *
    (Polynomial.C (i.1:ℝ) * Polynomial.X - Polynomial.C (i.2:ℝ))^k

theorem eval_moment (c : Coef) (k : ℕ) (a : ℝ) :
    Polynomial.eval a (momentPoly c k) = moment c a k := by
  simp [momentPoly,Polynomial.eval_finsetSum,moment,wt_formula,sub_eq_add_neg]

def regular (c : Coef) (x : ℝ) :=
  ∃ k, moment c x k ≠ 0 ∧ ∀ n < k, ∀ a, moment c a n = 0

theorem generic (u : Irrational α) (h : c ≠ 0) : {x | ¬ regular c x}.Finite := by
  classical
  have z : ∃ k, ∃ x, moment c x k ≠ 0 := by
    obtain ⟨k,g⟩ := exists_moment u h
    exact ⟨k,α,g⟩
  let k := Nat.find z
  obtain ⟨y,hy⟩ := Nat.find_spec z
  have p : momentPoly c k ≠ 0 := by
    intro e
    apply hy
    rw [← eval_moment,show Nat.find z = k from rfl,e,Polynomial.eval_zero]
  refine (Polynomial.finite_setOfPred_isRoot p).subset ?_
  intro x hx
  rw [Set.mem_ofPred_eq,Polynomial.IsRoot,eval_moment]
  by_contra l
  exact hx ⟨k,l,fun n g a => by_contra fun r => Nat.find_min z g ⟨a,r⟩⟩

end Cone
end FeedbackProof
end
