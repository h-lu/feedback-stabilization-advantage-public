module

public import FeedbackRates.Proofs.GlobalJetTail

/-!
# Compression in a space of moments on a chosen logarithm branch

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

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}
variable {t : ι → ℂ} {E : ℕ}

def moments (t : ι → ℂ) (V : Matrix κ ι ℂ) (o : κ → ℕ) :
    Matrix (Σ u, Fin (o u)) ι ℂ :=
  .of fun ⟨u,a⟩ i => V u i * (t i)^a.val

def block (t : ι → ℂ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (M J : ℕ) (b : ℕ) :
    Matrix (sample ι κ o M) ι ℂ :=
  .of fun ⟨m,u,k⟩ i => V u i *
    (series J (-t i) * taylor (m.val:ℂ) (X^b)).coeff k

theorem block_row (t : ι → ℂ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (u : κ)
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
    rw [series_read _ (by omega), neg_eq_neg_one_mul (t i:ℂ),mul_pow]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self _))

theorem block_rank [Fintype κ] (t : ι → ℂ) (V : Matrix κ ι ℂ) (h : ∀ u, o u ≤ J) (M b : ℕ) :
    (block t V o M J b).rank ≤ (moments t V o).rank := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨m,u,k⟩,rfl⟩
  exact block_row t V o _ (h _) b m k

def low (F : ℕ → ℂ[X]) (t : ι → ℂ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (M L J E : ℕ) :
    Matrix (sample ι κ o M) (ι × Fin L) ℂ :=
  .of fun ⟨m,u,k⟩ ⟨i,l⟩ => V u i * (approx E J (t i) m.val (F l)).coeff k

theorem expand (h : graded F) (l : Fin L) (x : ℂ) (m E J k : ℕ) :
    (approx E J x m (F l)).coeff k = ∑ b ∈ Finset.range (E+L),
      (series J (-x) * taylor (m:ℂ) (X^b)).coeff k * (series E x * F l).coeff b := by
  have a : (series E x * F l).natDegree < E+L :=
    natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt (series_degree x E)
      ((h _).2.trans_lt l.isLt))
  rw [approx]
  conv_lhs => rw [as_sum_range_C_mul_X_pow' _ a,map_sum,Finset.mul_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [taylor_mul,taylor_C,mul_left_comm,coeff_C_mul,mul_comm]

theorem compressed [Fintype κ] (t : ι → ℂ) (V : Matrix κ ι ℂ) (h : ∀ u, o u ≤ J)
    (g : graded F) (M L E : ℕ) :
    (low F t V o M L J E).rank ≤ (E+L) * (moments t V o).rank := by
  classical
  let W (b : ℕ) := (block t V o M J b).submatrix id (Prod.fst : ι × Fin L → ι) *
    diagonal fun ⟨i,l⟩ => (series E (t i) * F l).coeff b
  have a (b : ℕ) : (W b).rank ≤ (moments t V o).rank :=
    (rank_mul_le_left _ _).trans (((block t V o M J b).rank_submatrix_le _ _).trans
      (block_rank t V h M b))
  refine le_of_eq_of_le (congrArg Matrix.rank ?_) (Casoratian.sum_bound W a (E+L))
  ext ⟨m,u,k⟩ ⟨i,l⟩
  simp only [low,of_apply,expand g,Finset.mul_sum,Matrix.sum_apply,W,mul_diagonal,submatrix_apply,
    block,id_eq,mul_assoc]

def powers (t : ι → ℂ) := fun i => Complex.exp (t i)

theorem accuracy {R : ℝ} (b : ∀ i, ‖t i‖ ≤ B) (v : ∀ u i, ‖V u i‖ ≤ exp Y)
    (w : ∀ i (m : ℕ), m < M+Fintype.card ι → ‖t i*m‖ ≤ R)
    (s : 0 ≤ σ) (e : J ≤ E) (h : ∀ u, o u ≤ J)
    (p : ∀ (l m : ℕ), l < L → m < M+Fintype.card ι → Casoratian.small J H (taylor (m:ℂ) (F l))) :
    Kummer.Estimate.bounded (grid F (powers t) V o M L - low F t V o M L J E)
      (Y+(2*B+exp σ*R+H+2*J-σ*((E:ℝ)-J))) := by
  rintro ⟨m,u,k⟩ ⟨i,l⟩
  rw [Matrix.sub_apply]
  simp only [grid,low,powers,of_apply]
  rw [mul_comm _ (V u i),mul_assoc,← mul_sub,norm_mul,Real.exp_add]
  exact mul_le_mul (v u i) (error (b i) (w i _ m.isLt) s e (p _ _ l.isLt m.isLt)
    (k.isLt.trans_le (h u))) (norm_nonneg _) (Real.exp_pos _).le


end LogMatrix.GlobalJet
end FeedbackProof
end
