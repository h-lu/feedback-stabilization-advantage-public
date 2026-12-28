module

public import FeedbackRates.Proofs.PatchQuery

/-!
# Finite signed arrays with exact integral conditions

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

open LogTest
variable {q : Query} {u : ι → ℤ}

def sample (a : Cell) (x y : ℕ) : ℕ :=
  a 0 + a 1 * x + (a 2 + a 3 * x)*y

theorem sample.cast (a : Cell) (x y : ℕ) :
    (sample a x y:ℝ) = linear a x y := by simp [sample,linear]

def cancellations (w : ι → Cell) (K : ℕ) (u : ι → ℤ) : Prop :=
  ∀ j x y : Fin K, ∑ i, u i * (sample (w i) x.val y.val:ℤ)^j.val = 0

theorem cancellations.real :
    cancellations w K u ↔ moments w (fun i => (u i:ℝ)) K := by
  unfold cancellations moments
  have k (j x y : Fin K) : (∑ i, u i * (sample (w i) x.val y.val:ℤ)^j.val = 0) ↔
      ∑ i, (u i:ℝ) * linear (w i) x.val y.val ^ j.val = 0 := by
    rw [← Int.cast_eq_zero (α:=ℝ)]
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,sample.cast]
  exact forall_congr' fun j => forall_congr' fun x => forall_congr' fun y => k j x y

def allowed (n : ℕ) (u : Cube n → ℤ) : Prop :=
  u ≠ 0 ∧ (∀ i, (u i).natAbs ≤ 4^(n^6)) ∧ cancellations (sites n) (n^7) u

theorem two_bounds (k : ℕ) : exp k ≤ 4^k ∧ (4:ℝ)^k ≤ exp (2*k) := by
  have m : exp (1/2) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
  have a : exp 1 ≤ 4 := by
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
    exact (mul_le_mul m m (by positivity) (by positivity)).trans (by norm_num)
  have e : (4:ℝ) ≤ exp 2 := by
    have b : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul b b (by positivity) (by positivity))
  have v := pow_le_pow_left₀ (Real.exp_pos 1).le a k
  have y := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) e k
  rw [← Real.exp_nat_mul,mul_one] at v
  rw [← Real.exp_nat_mul,mul_comm] at y
  exact ⟨v,y⟩

theorem allowed.valid {d : Cube n → ℤ} (h : allowed n d) :
    valid n (fun i => (d i:ℝ)) := by
  refine ⟨?_,fun i => Zval.cast _,?_,cancellations.real.mp h.2.2⟩
  · intro e
    exact h.1 (funext fun i => Int.cast_eq_zero.mp (show (d i:ℝ) = 0 from congrFun e i))
  intro i
  have a := (two_bounds (n^6)).2
  rw [Nat.cast_pow] at a
  apply le_trans _ a
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast h.2.1 i

theorem integer_supply : ∀ᶠ n : ℕ in atTop, ∃ d, allowed n d := by
  filter_upwards [small_supply] with n h
  obtain ⟨c,e,z,l,r⟩ := h
  unfold Zval at z
  choose d v using z
  have y : c = fun i => (d i:ℝ) := funext v
  rw [y] at e r l
  refine ⟨d,?_,?_,cancellations.real.mpr r⟩
  · intro f
    exact e (funext fun i => by simp [f])
  intro i
  have k := (two_bounds (n^6)).1
  rw [Nat.cast_pow] at k
  have b := (l i).trans k
  rw [← Int.cast_abs,← Nat.cast_natAbs] at b
  exact_mod_cast b

end LogMatrix.Patch
end FeedbackProof
end
