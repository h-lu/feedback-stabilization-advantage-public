module

public import FeedbackRates.Proofs.ClusterRuling

/-!
# Clearing the rational output while controlling the mask

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Matrix Level
open Kummer.Estimate (approximates expense)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {r : ℝ} {l : Level} {T : Matrix ι κ ℤ[X]}

open Kummer.Estimate (trunc scale_le trunc_bound trunc_tail)
open Kummer.Clock (rank_sum)
variable {u : ι → ℝ} {v : κ → ℝ} {W : Matrix ι κ ℂ} {R σ Y : ℝ} {j : ℕ}

open Patch LogTest
variable {q : Query} {t : Fin 4 → ℝ} {a : ι → Cell} {b : κ → Cell}
variable {F : Matrix ι κ ℤ[X]} {L : ℕ} {U : ℝ}

def cleared (F : Matrix ι κ ℤ[X]) (Z : ι → κ → ℤ) : Matrix ι κ ℤ[X] :=
  Matrix.of fun i j => C (Z i j) * F i j

def clears (a : ι → Cell) (b : κ → Cell) (q : Query) (L : ℕ) (Z : ι → κ → ℤ) :=
  ∀ i j, (Z i j:ℚ) = L*(power q (a i) - power q (b j))

variable {Z : ι → κ → ℤ}

omit [Fintype ι] [Fintype κ] in
theorem short.clear (f : short F D H) (u : ∀ i j, |(Z i j:ℝ)| ≤ exp U) :
    short (cleared F Z) D (U+H) := by
  refine ⟨fun i j => (natDegree_C_mul_le _ _).trans (f.1 i j),?_⟩
  intro i j d
  rw [cleared,of_apply,coeff_C_mul,Int.cast_mul,abs_mul,Real.exp_add]
  exact mul_le_mul (u i j) (f.2 i j d) (abs_nonneg _) (Real.exp_pos _).le

omit [Fintype ι] [Fintype κ] in
theorem clears.at_point (u : clears a b q L Z) (F : Matrix ι κ ℤ[X]) (z : ℂ) :
    value (cleared F Z) z = (L:ℂ) • output F a b q z := by
  ext i j
  have d : (Z i j:ℂ) = L*((power q (a i):ℂ) - power q (b j)) := by exact_mod_cast u i j
  simp [value,cleared,output,act,d,mul_assoc]

omit [Fintype ι] [Fintype κ] in
theorem clears.exponential (u : clears a b q L Z) (h : queryData q)
    (F : Matrix ι κ ℤ[X]) (z : ℂ) :
    value (cleared F Z) z = act ((L:ℂ) • value F z)
      (exp ∘ (coordinate (table q) ∘ a)) (exp ∘ (coordinate (table q) ∘ b)) := by
  rw [u.at_point]
  ext i j
  simp only [act,output,of_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_apply,table.eval h]
  ring

omit [Fintype ι] [Fintype κ] in
theorem at_real (a : bounded p (exp H)) (b : p.natDegree ≤ D) (x : ℝ) :
    ‖(overC p).eval (x:ℂ)‖ ≤ exp (charge x H D) := by
  rw [eval_eq_sum_range,degree_over]
  have e : ‖(x:ℂ)‖ ≤ exp |x| := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |x|]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (exp H * exp (D*|x|)) (fun i k => ?_)).trans ?_)
  · rw [norm_mul,norm_pow]
    apply mul_le_mul (coef a _) _ (by positivity) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (norm_nonneg _) e i).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.le_of_lt_succ
      (Finset.mem_range.mp k)).trans b)) (abs_nonneg _)
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp,charge]
  linarith only [(Nat.cast_le (α:=ℝ)).mpr b,Nat.cast_nonneg (α:=ℝ) D]

omit [Fintype ι] [Fintype κ] in
theorem short.scale (f : short F D H) (u : (L:ℝ) ≤ exp U) (x : ℝ) (i : ι) (j : κ) :
    ‖((L:ℂ) • value F x) i j‖ ≤ exp (U + charge x H D) := by
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_natCast,value_apply,Real.exp_add]
  exact mul_le_mul u (at_real (f.2 i j) (f.1 i j) x) (norm_nonneg _) (Real.exp_pos _).le

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
