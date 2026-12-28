module

public import FeedbackRates.Proofs.CasoratianCriterion
public import FeedbackRates.Proofs.PhasesCriterion

/-!
# Taylor translation on arbitrary complex logarithm branches

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {A D l i j : ℕ} {R S : ℝ} {f g : ℂ[X]}
variable {x y : ℂ} {E : ℕ}

def trunc (k : ℕ) (z : ℂ) := ∑ j ∈ Finset.range k, z^j / (j.factorial:ℂ)

theorem trunc_tail (s : 0 ≤ σ) (z : ℂ) (k : ℕ) :
    ‖Complex.exp z - trunc k z‖ ≤ exp (exp σ * ‖z‖ - σ*k) := by
  have v : HasSum (fun n => z ^ n / (n.factorial:ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have a := (hasSum_nat_add_iff' k).mpr v
  have b := (hasSum_nat_add_iff' k).mpr (exponential (exp σ * ‖z‖))
  have p := Real.exp_pos (σ*k)
  rw [Real.exp_sub,le_div_iff₀ p,mul_comm]
  refine le_trans ?_ (sub_le_self _ (Finset.sum_nonneg (s:=Finset.range k)
    (f:=fun i => (exp σ * ‖z‖)^i/(i.factorial:ℝ)) fun _ _ => by positivity))
  rw [← abs_of_pos p,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul]
  refine (a.mul_left (exp (σ*k):ℂ)).norm_le_of_bounded b fun i => ?_
  rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p,← mul_div_assoc,mul_pow,← Real.exp_nat_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) i])) (by positivity))
      (by positivity)

def series (E : ℕ) (x : ℂ) : ℂ[X] := ∑ h ∈ Finset.range E, C (x^h/h.factorial) * X^h

theorem series_degree (x : ℂ) (E : ℕ) : (series E x).natDegree ≤ E := by
  apply natDegree_sum_le_of_forall_le
  intro h p
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact (Finset.mem_range.mp p).le)

theorem series_read (x : ℂ) (h : k < E) :
    (series E x).coeff k = x^k / k.factorial := by
  rw [series,finsetSum_coeff,Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr h)]
  · rw [coeff_C_mul,coeff_X_pow_self,mul_one]
  intro i _ ne
  simp [coeff_C_mul,coeff_X_pow,Ne.symm ne]

theorem series_shift (x : ℂ) (m : ℕ) (h : k ≤ E) :
    (taylor (m:ℂ) (series E x)).coeff k =
      (x^k / k.factorial) * trunc (E-k) (x*m) := by
  rw [series,map_sum,finsetSum_coeff,← Finset.sum_range_add_sum_Ico _ h,
    Finset.sum_Ico_eq_sum_range]
  simp only [taylor_mul,taylor_C,taylor_pow,taylor_X,coeff_C_mul,coeff_X_add_C_pow]
  rw [Finset.sum_eq_zero (s:=Finset.range k),zero_add,trunc,Finset.mul_sum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [Nat.cast_choose ℂ (Nat.le_add_right k i),Nat.add_sub_cancel_left]
    rw [pow_add,mul_pow]
    have t (j : ℕ) : (j.factorial:ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [t (k+i),t i,t k]
  intro i hi
  rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi),Nat.cast_zero,mul_zero,mul_zero]

theorem series_add (x y : ℂ) (h : k < J) :
    (series J x * series J y).coeff k = (x+y)^k / k.factorial := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,add_pow,
    Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have l := Finset.mem_range.mp hi
  dsimp
  rw [series_read _ (by omega),series_read _ (by omega),Nat.cast_choose ℂ (by omega)]
  have t (j : ℕ) : (j.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [t i,t k,t (k-i)]

theorem cancel (x : ℂ) (h : k < J) :
    (series J (-x) * series J x).coeff k = (1:ℂ[X]).coeff k := by
  rw [series_add _ _ h,neg_add_cancel]
  cases k <;> simp [coeff_one]


end LogMatrix.GlobalJet
end FeedbackProof
end
