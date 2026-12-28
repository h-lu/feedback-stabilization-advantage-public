module

public import FeedbackRates.Proofs.SheetsLevel

/-!
# Binomial weights at a denominator smaller than the side of the grid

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
variable {l : Cell}

theorem log_twice (p : 0 < U) : 2 * log U ≤ U := by
  have h : log ((U:ℝ)/2) ≤ U/2-1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem count_bound (v : 0 < N) (h : T = N*U) (y : N ≤ U) (m : Fintype.card ι ≤ T^4) :
    (Fintype.card ι:ℝ) ≤ exp (4*U) := by
  have p := v.trans_le y
  have a : (T:ℝ) ≤ exp U := by
    rw [h,Nat.cast_mul,← Real.log_le_iff_le_exp (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have u := Real.log_le_log (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr y)
    linarith [log_twice p]
  refine (show (Fintype.card ι:ℝ) ≤ (T:ℝ)^4 by exact_mod_cast m).trans ?_
  simpa only [Nat.cast_ofNat] using
    (pow_le_pow_left₀ (by positivity) a 4).trans_eq (Real.exp_nat_mul (U:ℝ) 4).symm

theorem weight_bound (v : 0 < N) (a : k ≤ N*U) (e : ℕ) :
    (k.choose e : ℝ) ≤ exp (e*log N + U) := by
  refine (Nat.choose_le_pow_div e k).trans ?_
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity)]
  have u : (k:ℝ) ≤ (N:ℝ)*U := by exact_mod_cast a
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) u e)
    (by positivity : 0 ≤ (e.factorial:ℝ))).trans
  rw [mul_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _)
    (by positivity)

def choose4 (u l : Cell) : ℕ := ∏ j, (u j).choose (l j)

theorem choose4_bound (v : 0 < N) (h : T = N*U) (s : N*n ≤ U)
    {u : Cell} (p : box T u) (x : Divided.width l ≤ 4*n) :
    (choose4 u l:ℝ) ≤ exp (8*U) := by
  have a : ∀ i, u i ≤ N*U := fun i => h ▸ p i
  rw [choose4,Nat.cast_prod]
  apply le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun j _ => weight_bound v (a j) (l j)))
  rw [← Real.exp_sum,Real.exp_le_exp,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Nat.cast_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  have b : (∑ i, l i:ℕ) * N ≤ 4*U := by
    have g := Nat.mul_le_mul_right N x
    unfold Divided.width at g
    linarith
  have b' : (↑(∑ i, l i:ℕ):ℝ)*N ≤ 4*U := by exact_mod_cast b
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (α:=ℝ) N))
    (Nat.cast_nonneg (α:=ℝ) (∑ i, l i))]

def coeff (w : ι → Cell) (c : ι → ℤ) (l : Cell) (i : ι) := c i * (choose4 (w i) l:ℤ)

omit [Fintype ι] in
theorem coeff_real (w : ι → Cell) (c : ι → ℤ) (l : Cell) :
    (fun i => (coeff w c l i:ℝ)) = multi w (fun i => (c i:ℝ)) l := by
  funext i
  simp only [coeff,choose4,Fin.prod_univ_four,multi,factor,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,mul_assoc]

end Sheets
end Kummer
end FeedbackProof
end
