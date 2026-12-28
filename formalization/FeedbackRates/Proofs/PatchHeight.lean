module

public import FeedbackRates.Proofs.PatchEvaluation
public import FeedbackRates.Proofs.ExpGrid

/-!
# Clearing the four coordinates with a common denominator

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

def box (T : ℕ) (a : Cell) : Prop := ∀ j, a j ≤ T

def cost (B : ℝ) (t : Fin 4 → ℝ) : Prop :=
  0 ≤ B ∧ ∑ j, |t j| ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ exp B ∧
  ∀ ⦃T : ℕ⦄ ⦃a : Cell⦄, box T a → Zval (δ^T * exp (coordinate t a))

theorem coordinate_sum (t : Fin 4 → ℝ) (a : Cell) :
    coordinate t a = ∑ j, (a j:ℝ)*t j := by
  rw [coordinate,Fin.sum_univ_four]

theorem cost.size (f : cost B t) {a : Cell} (h : box T a) :
    |coordinate t a| ≤ T*B := by
  rw [coordinate_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left f.2.1 (Nat.cast_nonneg T))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (abs_nonneg _)

theorem cost.exists_bound (v : ∀ j, rationalExp (t j)) : ∃ B, cost B t := by
  choose d h z using fun j => rational_height (v j)
  let δ := ∏ j, d j
  have p : 0 < δ := Finset.prod_pos (fun j _ => h j)
  refine ⟨max (∑ j, |t j|) (log δ),le_max_of_le_left (by positivity),le_max_left _ _,
    δ,p,(Real.log_le_iff_le_exp p).mp (le_max_right _ _),?_⟩
  intro T a b
  rw [coordinate_sum,Real.exp_sum,show δ = _ from rfl,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact whole_prod fun j _ => z j (b j)

theorem cost.clear (f : cost B t) (b : ∀ i, box T (w i)) (z : ∀ i, Zval (c i)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ exp (T*B) ∧ Zval (δ * atExp w c t) := by
  obtain ⟨_,_,δ,p,u,v⟩ := f
  rw [Real.exp_nat_mul]
  refine ⟨δ^T,by positivity,pow_le_pow_left₀ p.le u _,?_⟩
  rw [atExp,Finset.mul_sum]
  apply Zval.sum
  intro i
  rw [mul_left_comm]
  exact (z i).mul (v (b i))

theorem moments.exact {σ : ℝ} (h : moments w c K) (y : cone t) (u : t 0 ≠ 0)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (l : ∀ i, |c i| ≤ exp H)
    (z : ∀ i, Zval (c i)) (b : ∀ i, box T (w i)) (f : cost B t) (s : 0 ≤ σ)
    (j : 2*H + (1+exp σ)*(T*B) < σ*K) : atExp w c t = 0 := by
  obtain ⟨δ,p,d,v⟩ := f.clear b z
  by_contra e
  have r := (integral_lower e p v).trans (mul_le_mul d
    (h.small y u num l (fun i => f.size (b i)) s) (abs_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.one_le_exp_iff] at r
  linarith

end LogMatrix.Patch
end FeedbackProof
end
