module

public import FeedbackRates.Proofs.TorusJets

/-!
# Interpolation of directional derivatives at distinct first coordinates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

theorem step_van (h : van w s k p) (r : aeval s q = (0:ℝ)) :
    van w s (k+1) (p*q) := by
  intro i b
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with e|e
  · exact h.times q _ e
  rw [e,leading h,r,mul_zero]

theorem first_jet (h : van w s k p) (r : aeval s q = (0:ℝ)) :
    order w s (k+1) (p*q) = (k+1:ℝ) * order w s k p * order w s 1 q := by
  induction k generalizing p with
  | zero =>
    rw [next_order,begin_order,rise_mul,map_add,map_mul,r,map_mul]
    simp only [begin_order,next_order,mul_zero,zero_add,Nat.cast_zero,one_mul]
  | succ k ih =>
    rw [next_order,rise_mul,map_add,ih (van_succ.mp h).2,leading h,next_order]
    rw [begin_order,next_order]
    push_cast
    ring

def line (y : ℝ) : Ring2 := X 0 - C y

theorem line_eval : aeval s (line x) = (s 0-x : ℝ) := by simp [line]

theorem line_power (w s : Fin 2 → ℝ) (k : ℕ) : van w s k (line (s 0)^k) := by
  induction k with
  | zero => exact van.zero
  | succ k ih => rw [pow_succ]; exact step_van ih (by rw [line_eval,sub_self])

theorem line_order (c : w 0 ≠ 0) (e : s 0 ≠ 0) (k : ℕ) :
    order w s k (line (s 0)^k) ≠ 0 := by
  induction k with
  | zero => simp [begin_order]
  | succ k ih =>
    rw [pow_succ,first_jet (line_power w s k) (by rw [line_eval,sub_self])]
    have u : order w s 1 (line (s 0)) = w 0 * s 0 := by
      rw [next_order,begin_order,line,rise_linear,map_smul,smul_eq_mul,aeval_X]
    rw [u]
    exact mul_ne_zero (mul_ne_zero (by positivity) ih) (mul_ne_zero c e)

variable [Fintype ι]

theorem isolate (c : w 0 ≠ 0) (e : ∀ i, a i 0 ≠ 0)
    (inj : Function.Injective fun i => a i 0) (i : ι) (l L : ℕ) :
    ∃ p, van w (a i) l p ∧ order w (a i) l p ≠ 0 ∧
      ∀ j, j ≠ i → van w (a j) L p := by
  classical
  let g j := line (a j 0)^L
  let s := Finset.univ.erase i
  refine ⟨line (a i 0)^l * ∏ j ∈ s, g j,(line_power _ _ _).times _,?_,?_⟩
  · rw [leading (line_power _ _ _),map_prod]
    refine mul_ne_zero (line_order c (e i) _) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    have m := (Finset.mem_erase.mp hj).1
    rw [show g j = line (a j 0) ^ L from rfl,map_pow,line_eval]
    exact pow_ne_zero _ (sub_ne_zero.mpr (inj.ne m.symm))
  intro j h
  have hj : j ∈ s := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  rw [mul_comm,← Finset.mul_prod_erase _ g hj,mul_assoc]
  exact (line_power _ _ _).times _

theorem interpolate (c : w 0 ≠ 0) (e : ∀ i, a i 0 ≠ 0)
    (inj : Function.Injective fun i => a i 0) (L : ℕ) (f : ι → ℕ → ℝ) :
    ∃ p, ∀ i j, j < L → order w (a i) j p = f i j := by
  classical
  induction L with
  | zero => exact ⟨0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ L ih =>
    obtain ⟨p,h⟩ := ih
    choose g s n r using fun i => isolate c e inj i L (L+1)
    let b i := (f i L-order w (a i) L p)/order w (a i) L (g i)
    refine ⟨p+∑ i, b i • g i,fun i j hj => ?_⟩
    rw [map_add,map_sum,Fintype.sum_eq_single i fun k h => by
      rw [map_smul,r k i h.symm j hj,smul_zero],map_smul,smul_eq_mul]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|l
    · rw [s _ _ l,mul_zero,add_zero,h i j l]
    subst j
    rw [show b i = _ from rfl,div_mul_cancel₀ _ (n i),add_sub_cancel]

end Torus
end FeedbackProof
end
