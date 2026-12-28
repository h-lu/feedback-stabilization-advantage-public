module

public import FeedbackRates.Proofs.SheetsRank

/-!
# A coefficient test for substitutions on a chain or on a rectangular table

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
variable {l : Cell} {R : Cell → ℚ} {F : κ → Cell → ℚ}
variable [DecidableEq ρ] {Q : Shape ρ}

def ordered (Q : Shape ρ) : Fin 4 → ρ := ![Q.a,Q.c,Q.d,Q.b]

def basic (Q : Shape ρ) (j : Fin 4) (i : ρ) : ℕ := if i = ordered Q j then 1 else 0

def part (E : Fin 4 → ρ → ℕ) (i j : ρ) : ℤ :=
  (E 0 i:ℤ) * E 3 j - (E 1 i:ℤ) * E 2 j

def polar (E : Fin 4 → ρ → ℕ) (i j : ρ) : ℤ := part E i j + part E j i

def permits (Q : Shape ρ) (E : Fin 4 → ρ → ℕ) : Prop :=
  (∃ i, 0 < E 0 i) ∧ ∃ k : ℤ, ∀ i j, polar E i j = k * polar (basic Q) i j

omit [Fintype ρ] in
theorem plain (Q : Shape ρ) : permits Q (basic Q) :=
  ⟨⟨ordered Q 0,by simp [basic]⟩,1,fun _ _ => (one_mul _).symm⟩

theorem standard (Q : Shape ρ) (f : ρ → ℝ) (j : Fin 4) :
    transform (basic Q) f j = f (ordered Q j) := by
  simp [transform,basic,ite_mul]

omit [DecidableEq ρ] in
theorem quadratic (E : Fin 4 → ρ → ℕ) (f : ρ → ℝ) :
    ∑ i, ∑ j, (part E i j:ℝ) * f i * f j =
      transform E f 0 * transform E f 3 - transform E f 1 * transform E f 2 := by
  simp only [transform,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold part
    push_cast
    ring

omit [DecidableEq ρ] in
theorem expand (E : Fin 4 → ρ → ℕ) (f : ρ → ℝ) :
    ∑ i, ∑ j, (polar E i j:ℝ) * f i * f j =
      2*(transform E f 0 * transform E f 3 - transform E f 1 * transform E f 2) := by
  simp only [polar,Int.cast_add,add_mul,Finset.sum_add_distrib]
  rw [← quadratic,two_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem substitute (h : permits Q E) (p : ∀ i, 0 < f i) (y : Q.quad f = 0) :
    cone (transform E f) ∧ transform E f 0 ≠ 0 := by
  obtain ⟨⟨i,u⟩,k,v⟩ := h
  refine ⟨?_,(Finset.sum_pos' (s:=Finset.univ) (f:=fun j => (E 0 j:ℝ)*f j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (p j).le)
    ⟨i,Finset.mem_univ i,mul_pos (Nat.cast_pos.mpr u) (p i)⟩).ne'⟩
  have t := expand E f
  simp only [v,Int.cast_mul,mul_assoc,← Finset.mul_sum] at t
  have j := expand (basic Q) f
  simp only [standard] at j
  have w : (∑ i, ∑ j, (polar (basic Q) i j:ℝ) * f i * f j) = 0 :=
    j.trans (by change 2*Q.quad f = 0; rw [y,mul_zero])
  simp only [mul_assoc] at w
  unfold cone
  rw [w,mul_zero] at t
  linarith only [t]

end Sheets
end Kummer
end FeedbackProof
end
