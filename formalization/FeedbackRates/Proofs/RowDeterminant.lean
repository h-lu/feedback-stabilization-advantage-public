module

public import FeedbackRates.Proofs.PacketPrice

/-!
# Row expansions with an explicit loss for the dimension of a matrix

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
variable [Fintype ι] [DecidableEq ι]
  {M X E : Matrix ι ι ℂ} {Z : Matrix ι ι A}

def combine (s : Finset ι) (X E : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of (s.piecewise X.row E.row)

theorem expand (X E : Matrix ι ι ℂ) : (X+E).det = ∑ s, (combine s X E).det :=
  detRowAlternating.toMultilinearMap.map_add_univ X.row E.row

theorem necessary_rows (s : Finset ι) (p : (combine s X E).det ≠ 0) :
    s.card ≤ X.rank := by
  have h := (linearIndependent_rows_of_det_ne_zero p).comp (fun i : s => i.val)
    Subtype.val_injective
  rw [rank_eq_finrank_span_row,← Fintype.card_coe,← finrank_span_eq_card h]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,(Finset.piecewise_eq_of_mem _ X.row E.row i.property).symm⟩

theorem det_bound (f : ι → ℝ) (a : ∀ i j, ‖X i j‖ ≤ exp (f i)) :
    ‖X.det‖ ≤ (Fintype.card ι).factorial * exp (∑ i, f i) := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ?_
  rw [← Fintype.card_perm,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro σ _
  have one : ‖((Equiv.Perm.sign σ : ℤ):ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  rw [norm_mul,one,one_mul,norm_prod,← Equiv.sum_comp σ f,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => a _ _

theorem penalty [Fintype κ] [DecidableEq κ] (p : 0 ≤ K) (s : Finset κ)
    (q : s.card + d ≤ Fintype.card κ) :
    ∑ i : κ, (B-K + if i ∈ s then K else 0) ≤ Fintype.card κ * B - d*K := by
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem_eq s (fun _ => K)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have e : (s.card:ℝ) + d ≤ Fintype.card κ := by exact_mod_cast q
  linarith only [mul_le_mul_of_nonneg_right e p]

theorem det_part (p : 0 ≤ K) (a : ∀ i j, ‖X i j‖ ≤ exp B)
    (b : ∀ i j, ‖E i j‖ ≤ exp (B-K)) (l : X.rank + d ≤ Fintype.card ι) (s : Finset ι) :
    ‖(combine s X E).det‖ ≤ (Fintype.card ι).factorial * exp (Fintype.card ι * B - d*K) := by
  by_cases f : (combine s X E).det = 0
  · rw [f,norm_zero]; positivity
  refine le_trans (det_bound (fun i => B-K + if i ∈ s then K else 0) ?_) ?_
  · intro i j
    by_cases r : i ∈ s
    · simpa [combine,Finset.piecewise,r] using a i j
    simpa [combine,Finset.piecewise,r] using b i j
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (penalty p s ((Nat.add_le_add_right (necessary_rows s f) d).trans l))) (by positivity)

def expense (n : ℕ) (B : ℝ) := n*(B+log (2*(n+1:ℝ)))

theorem factorial_estimate (n d : ℕ) (B K : ℝ) :
    (2:ℝ)^n * (n.factorial * exp (n * B - d*K)) ≤ exp (expense n B - d*K) := by
  have t : (n.factorial:ℝ) ≤ (n+1:ℝ)^n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left n.le_succ _)
  rw [expense,mul_add,add_sub_right_comm,add_comm,Real.exp_add,Real.exp_nat_mul,
    Real.exp_log (by positivity),mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le) (by positivity)

theorem det_close (p : 0 ≤ K) (a : ∀ i j, ‖X i j‖ ≤ exp B)
    (b : ∀ i j, ‖E i j‖ ≤ exp (B-K)) (l : X.rank + d ≤ Fintype.card ι) :
    ‖(X+E).det‖ ≤ exp (expense (Fintype.card ι) B - d*K) := by
  rw [expand]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun s _ => det_part p a b l s)).trans ?_)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat] using factorial_estimate (Fintype.card ι) d B K

theorem det_coarse (a : ∀ i j, ‖M i j‖ ≤ exp B) :
    ‖M.det‖ ≤ exp (expense (Fintype.card ι) B) := by
  have e := det_close (K:=0) (d:=0) le_rfl a
    (E:=0) (fun i j => by simpa using (Real.exp_pos B).le)
    (by simpa using M.rank_le_card_width)
  simpa using e

end Estimate

end Kummer
end FeedbackProof
end
