module

public import FeedbackRates.Proofs.ShiftCosts

/-!
# Volume distortion under a change of columns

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

open Matrix
variable [Fintype ι] [Fintype κ]
  {M X E : Matrix ι κ ℂ} {Z : Matrix ι κ A}

variable [DecidableEq ι]

variable {τ : Type} [Fintype τ]

def small (M : Matrix ι κ ℂ) (B : ℝ) : Prop :=
  ∀ c : ι ↪ κ, ‖(M.submatrix id c).det‖ ≤ exp B

theorem norm_factor (M : Matrix ι κ ℂ) (V : Matrix κ ι ℂ) (h : small M B)
    (a : ∀ f : ι ↪ κ, ‖(V.submatrix f id).det‖ ≤ exp Y) :
    ‖(M*V).det‖ ≤ exp (B + Fintype.card κ + Y) := by
  have p : (0:ℝ) < ↑(Fintype.card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  have t (f : ι → κ) : ‖(M.submatrix id f).det * (V.submatrix f id).det‖ ≤ exp (B+Y) := by
    by_cases b : (M.submatrix id f).det = 0
    · rw [b,zero_mul,norm_zero]; positivity
    let c : ι ↪ κ := ⟨f,injective_columns M f b⟩
    rw [norm_mul,Real.exp_add]
    exact mul_le_mul (h c) (a c) (norm_nonneg _) (Real.exp_pos _).le
  have e := (norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul Finset.univ _ _ (fun f _ => t f))
  rw [all_minors,norm_mul,Complex.norm_natCast,Finset.card_univ,Fintype.card_fun,
    nsmul_eq_mul,Nat.cast_pow] at e
  apply le_of_mul_le_mul_left _ p
  have k := (div_le_iff₀ p).mp
    (Real.pow_div_factorial_le_exp (Fintype.card κ) (Nat.cast_nonneg _) (Fintype.card ι))
  refine e.trans ?_
  rw [add_right_comm B,Real.exp_add _ (Fintype.card κ),mul_comm (exp (B+Y)),← mul_assoc,
    mul_comm _ (exp (Fintype.card κ))]
  exact mul_le_mul_of_nonneg_right k (Real.exp_pos _).le

omit [DecidableEq ι] in
theorem sum_selection (f : κ → ℝ) (p : ∀ i, 0 ≤ f i) (c : ι ↪ κ) :
    ∑ i, f (c i) ≤ ∑ i, f i := by
  simpa only [Finset.sum_map] using Finset.sum_le_sum_of_subset_of_nonneg (f:=f)
    (Finset.subset_univ (Finset.univ.map c)) (fun i _ _ => p i)

theorem small.extend {V : Matrix κ τ ℂ} (h : small M B)
    {f : κ → ℝ} (p : ∀ i, 0 ≤ f i)
    (a : ∀ i, energy (V.row i) ≤ exp (2 * f i)) :
    small (M*V) (B + Fintype.card κ + ∑ i, f i) := by
  intro c
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
  apply norm_factor _ _ h
  intro d
  refine (volume (fun i => f (d i)) ?_).trans (Real.exp_le_exp.mpr (sum_selection f p d))
  intro i
  rw [submatrix_submatrix]
  exact (energy_restriction V d c i).trans (a (d i))

theorem small.upper_volume (h : small M B) (v : 0 < content M) :
    logVolume M ≤ B + Fintype.card κ / 2 := by
  have t := (Real.log_le_iff_le_exp v).mpr (gram_upper M h)
  unfold logVolume
  linarith

theorem small.volume (v : 0 < content M) : small M (logVolume M) := by
  intro c
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (exp _),← Real.exp_add,logVolume,add_halves,Real.exp_log v]
  exact gram_lower M c

end Estimate

end Kummer
end FeedbackProof
end
