module

public import FeedbackRates.Proofs.CasoratianBinBounds

/-!
# The shifted truncated exponential and the cancelling local factor

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {D A l i j : ℕ} {R S : ℝ} {f g : ℂ[X]}
variable {x y : ℝ} {E : ℕ}
open Kummer.Estimate (trunc trunc_bound trunc_tail)

def series (E : ℕ) (x : ℝ) : ℂ[X] := ∑ h ∈ Finset.range E, C ((x:ℂ)^h/h.factorial) * X^h

theorem series_degree (x : ℝ) (E : ℕ) : (series E x).natDegree ≤ E := by
  apply natDegree_sum_le_of_forall_le
  intro h p
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact (Finset.mem_range.mp p).le)

theorem series_read (x : ℝ) (h : k < E) :
    (series E x).coeff k = (x:ℂ)^k / k.factorial := by
  rw [series,finsetSum_coeff,Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr h)]
  · rw [coeff_C_mul,coeff_X_pow_self,mul_one]
  intro i _ ne
  simp [coeff_C_mul,coeff_X_pow,Ne.symm ne]

theorem series_shift (x : ℝ) (m : ℕ) (h : k ≤ E) :
    (taylor (m:ℂ) (series E x)).coeff k =
      ((x:ℂ)^k / k.factorial) * (trunc (E-k) (x*m) : ℂ) := by
  rw [series,map_sum,finsetSum_coeff,← Finset.sum_range_add_sum_Ico _ h,
    Finset.sum_Ico_eq_sum_range]
  simp only [taylor_mul,taylor_C,taylor_pow,taylor_X,coeff_C_mul,coeff_X_add_C_pow]
  rw [Finset.sum_eq_zero (s:=Finset.range k),zero_add,trunc,Complex.ofReal_sum,Finset.mul_sum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [Nat.cast_choose ℂ (Nat.le_add_right k i),Nat.add_sub_cancel_left]
    push_cast
    rw [pow_add,mul_pow]
    have t (j : ℕ) : (j.factorial:ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [t (k+i),t i,t k]
  intro i hi
  rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi),Nat.cast_zero,mul_zero,mul_zero]

theorem series_add (x y : ℝ) (h : k < J) :
    (series J x * series J y).coeff k = ((x+y:ℝ):ℂ)^k / k.factorial := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Complex.ofReal_add,add_pow,
    Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have l := Finset.mem_range.mp hi
  dsimp
  rw [series_read _ (by omega),series_read _ (by omega),Nat.cast_choose ℂ (by omega)]
  have t (j : ℕ) : (j.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [t i,t k,t (k-i)]

theorem cancel (x : ℝ) (h : k < J) :
    (series J (-x) * series J x).coeff k = (1:ℂ[X]).coeff k := by
  rw [series_add _ _ h,neg_add_cancel,Complex.ofReal_zero]
  cases k <;> simp [coeff_one]

end LogMatrix.Casoratian
end FeedbackProof
end
