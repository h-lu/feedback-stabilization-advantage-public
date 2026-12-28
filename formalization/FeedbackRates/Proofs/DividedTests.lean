module

public import FeedbackRates.Proofs.DividedPrices

/-!
# A universal finite test over the rationals at each positive scale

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
variable {g C : ℕ}
open LogTest
variable {a : Grid T → ℤ} {q : Query}

def valueAt (q : Query) (a : Grid T → ℤ) (l : Cell) : ℚ :=
  ∑ i, (a i:ℚ) * (∏ d, (((cells T i d).choose (l d)):ℚ)) * power q (cells T i)

def agrees (q : Query) (a : Grid T → ℤ) (n : ℕ) :=
  ∀ l, width l ≤ 4*n → valueAt q a l = 0

theorem compute (h : queryData q) (l : Cell) :
    (valueAt q a l:ℝ) = atExp (cells T) (multi (cells T) (fun i => (a i:ℝ)) l) (table q) := by
  simp only [valueAt,atExp,table.eval h,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_intCast,Fin.prod_univ_four,multi,factor,mul_assoc]

theorem coincidence (h : queryData q) (d : coincident q) (b : constant q ≤ C)
    (p : 0 < T) (v : permitted T C n a) : agrees q a n := by
  have r (i : Fin 4) : 0 < table q i := Real.log_pos (base_lower h i)
  have f : table q 1 / table q 0 = table q 3 / table q 2 := d
  have e : cone (table q) := by
    rw [cone,mul_comm]
    exact ((div_eq_div_iff (r 0).ne' (r 2).ne').mp f).symm
  intro l m
  rw [← Rat.cast_eq_zero (α:=ℝ),compute h]
  exact propagated (base_bound h) (r 0).ne' e (big b).2 p v m

theorem isolation (h : a ≠ 0) : ∃ i, a i ≠ 0 ∧
    ∀ j, j ≠ i → (a j:ℚ) * (∏ d, (((cells T j d).choose (cells T i d)):ℚ)) = 0 := by
  let s := Finset.univ.filter fun i => a i ≠ 0
  have k (i : Grid T) : i ∈ s ↔ a i ≠ 0 := by simp [s]
  have l : s.Nonempty := by
    by_contra b
    exact h (funext fun i => by
      by_contra e
      exact b ⟨i,(k i).mpr e⟩)
  obtain ⟨i,p,u⟩ := Finset.exists_maximal l
  refine ⟨i,(k i).mp p,fun j e => ?_⟩
  by_cases n : a j = 0
  · simp [n]
  have r : ¬ i ≤ j := fun d => e (le_antisymm (u ((k j).mpr n) d) d)
  obtain ⟨d,v⟩ := not_forall.mp (show ¬ ∀ d, i d ≤ j d from r)
  have y : cells T j d < cells T i d := lt_of_not_ge v
  rw [Finset.prod_eq_zero (Finset.mem_univ d)
    (show (↑((cells T j d).choose (cells T i d)):ℚ) = 0 by simp [Nat.choose_eq_zero_of_lt y]),
    mul_zero]

theorem rejected (h : queryData q) (d : a ≠ 0) : ¬ agrees q a T := by
  obtain ⟨i,v,u⟩ := isolation d
  have b : (power q (cells T i):ℝ) ≠ 0 :=
    (table.eval h _).symm ▸ (Real.exp_pos _).ne'
  intro x
  have y := x _ (maximum _ (covers T i))
  rw [valueAt,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ e => by rw [u _ e,zero_mul])] at y
  simp only [Nat.choose_self,Nat.cast_one,Finset.prod_const_one,mul_one,mul_eq_zero,
    Int.cast_eq_zero,v,false_or] at y
  exact b (by rw [y,Rat.cast_zero])
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
