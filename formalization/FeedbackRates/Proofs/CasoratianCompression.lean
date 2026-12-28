module

public import FeedbackRates.Proofs.CasoratianMomentRank

/-!
# Reassembly with one copy of the moment space per coefficient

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

def low (F : ℕ → ℂ[X]) (t : ι → ℝ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (M L J E : ℕ) :
    Matrix (sample ι κ o M) (ι × Fin L) ℂ :=
  .of fun ⟨m,u,k⟩ ⟨i,l⟩ => V u i * (approx E J (t i) m.val (F l)).coeff k

theorem expand (h : graded F) (l : Fin L) (x : ℝ) (m E J k : ℕ) :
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

theorem compressed [Fintype κ] (t : ι → ℝ) (V : Matrix κ ι ℂ) (h : ∀ u, o u ≤ J)
    (g : graded F) (M L E : ℕ) :
    (low F t V o M L J E).rank ≤ (E+L) * (moments t V o).rank := by
  classical
  let W (b : ℕ) := (block t V o M J b).submatrix id (Prod.fst : ι × Fin L → ι) *
    diagonal fun ⟨i,l⟩ => (series E (t i) * F l).coeff b
  have a (b : ℕ) : (W b).rank ≤ (moments t V o).rank :=
    (rank_mul_le_left _ _).trans (((block t V o M J b).rank_submatrix_le _ _).trans
      (block_rank t V h M b))
  refine le_of_eq_of_le (congrArg Matrix.rank ?_) (sum_bound W a (E+L))
  ext ⟨m,u,k⟩ ⟨i,l⟩
  simp only [low,of_apply,expand g,Finset.mul_sum,Matrix.sum_apply,W,mul_diagonal,submatrix_apply,
    block,id_eq,mul_assoc]

def powers (t : ι → ℝ) := fun i => (exp (t i):ℂ)

theorem accuracy {R : ℝ} (b : ∀ i, |t i| ≤ B) (v : ∀ u i, ‖V u i‖ ≤ exp Y)
    (w : ∀ i (m : ℕ), m < M+Fintype.card ι → |t i*m| ≤ R)
    (s : 0 ≤ σ) (e : J ≤ E) (h : ∀ u, o u ≤ J)
    (p : ∀ (l m : ℕ), l < L → m < M+Fintype.card ι → small J H (taylor (m:ℂ) (F l))) :
    Kummer.Estimate.bounded (grid F (powers t) V o M L - low F t V o M L J E)
      (Y+(2*B+exp σ*R+H+2*J-σ*((E:ℝ)-J))) := by
  rintro ⟨m,u,k⟩ ⟨i,l⟩
  rw [Matrix.sub_apply]
  simp only [grid,low,powers,of_apply]
  rw [mul_comm _ (V u i),mul_assoc,← mul_sub,norm_mul,Real.exp_add]
  exact mul_le_mul (v u i) (error (b i) (w i _ m.isLt) s e (p _ _ l.isLt m.isLt)
    (k.isLt.trans_le (h u))) (norm_nonneg _) (Real.exp_pos _).le

end LogMatrix.Casoratian
end FeedbackProof
end
