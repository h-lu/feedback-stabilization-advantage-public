module

public import FeedbackRates.Proofs.CasoratianApproximation

/-!
# Compressing the local exponential factors into a common space of rows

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

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}
variable {t : ι → ℝ} {E : ℕ}

def moments (t : ι → ℝ) (V : Matrix κ ι ℂ) (o : κ → ℕ) :
    Matrix (Σ u, Fin (o u)) ι ℂ :=
  .of fun ⟨u,a⟩ i => V u i * (t i : ℂ)^a.val

def block (t : ι → ℝ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (M J : ℕ) (b : ℕ) :
    Matrix (sample ι κ o M) ι ℂ :=
  .of fun ⟨m,u,k⟩ i => V u i *
    (series J (-t i) * taylor (m.val:ℂ) (X^b)).coeff k

theorem block_row (t : ι → ℝ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (u : κ)
    (h : o u ≤ J) (b : ℕ) (m : Fin (M + Fintype.card ι)) (k : Fin (o u)) :
    (block t V o M J b).row ⟨m,u,k⟩ ∈ Submodule.span ℂ (range (moments t V o).row) := by
  let a (j : Fin (k.val+1)) : Fin (o u) := ⟨j.val,by omega⟩
  let w (j : Fin (k.val+1)) := (-1:ℂ)^j.val / j.val.factorial *
    (taylor (m.val:ℂ) (X^b)).coeff (k.val-j.val)
  have e : (block t V o M J b).row ⟨m,u,k⟩ =
      ∑ j, w j • (moments t V o).row ⟨u,a j⟩ := by
    funext i
    simp only [block,moments,row_apply,of_apply,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Fin.sum_univ_eq_sum_range,Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,a]
    apply Finset.sum_congr rfl
    intro j _
    rw [series_read _ (by omega), Complex.ofReal_neg,neg_eq_neg_one_mul (t i:ℂ),mul_pow]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self _))

variable [Fintype κ]

theorem block_rank (t : ι → ℝ) (V : Matrix κ ι ℂ) (h : ∀ u, o u ≤ J) (M b : ℕ) :
    (block t V o M J b).rank ≤ (moments t V o).rank := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨m,u,k⟩,rfl⟩
  exact block_row t V o _ (h _) b m k

theorem sum_bound (W : ℕ → Matrix κ ι ℂ) (h : ∀ b, (W b).rank ≤ K) (E : ℕ) :
    (∑ b ∈ Finset.range E, W b).rank ≤ E * K := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul]
    exact (Kummer.Clock.rank_sum _ _).trans (Nat.add_le_add ih (h _))

end LogMatrix.Casoratian
end FeedbackProof
end
