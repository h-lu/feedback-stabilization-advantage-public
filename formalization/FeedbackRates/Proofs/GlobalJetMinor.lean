module

public import FeedbackRates.Proofs.GlobalJetWitness

/-!
# Separating real height from the cost of the logarithm branch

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


variable {S R : ℝ} {x : ι → ℂ} {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {A D E : ℕ}

omit [Fintype ι] in
theorem branch_bound (b : ∀ i, ‖x i‖ ≤ R) (m : ℕ) (a : m < M+N) (i : ι) :
    ‖x i*m‖ ≤ ((M:ℝ)+N)*R := by
  rw [norm_mul,Complex.norm_natCast,mul_comm,← Nat.cast_add]
  exact mul_le_mul (Nat.cast_le.mpr a.le) (b i) (norm_nonneg _) (Nat.cast_nonneg _)

theorem global_bound (b : ∀ i, (x i).re ≤ B) (z : 0 ≤ B)
    (v : ∀ u i, ‖V u i‖ ≤ exp Y)
    (s : 0 ≤ S) (j : 0 < J) (h : ∀ u, o u ≤ J) (M L : ℕ) :
    Kummer.Estimate.bounded (grid (Casoratian.balanced J) (powers x) V o M L)
      (Y+(((M:ℝ)+Fintype.card ι)*B+budget L J M (Fintype.card ι) S)) := by
  rintro ⟨m,u,k⟩ ⟨i,l⟩
  simp only [grid,of_apply,powers,norm_mul,norm_pow,Complex.norm_exp,← Real.exp_nat_mul]
  rw [mul_comm _ ‖V u i‖,mul_assoc,Real.exp_add,Real.exp_add]
  have a : (m.val:ℝ)*(x i).re ≤ ((M:ℝ)+Fintype.card ι)*B := by
    rw [← Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left (b i) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m.isLt.le) z)
  exact mul_le_mul (v u i) (mul_le_mul (Real.exp_le_exp.mpr a)
    (tile_cost s j l.isLt m.isLt _ (k.isLt.trans_le (h _))) (norm_nonneg _)
      (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le

open Kummer.Estimate (expense)
variable [Fintype κ] {F U : Matrix κ ι ℂ} {δ : ℝ}

theorem determinant (a : (D:ℝ) ≤ exp Y) (b : Kummer.Estimate.bounded F B) (q : 0 ≤ δ)
    (n : U.rank ≤ N) (d : δ = 0 ∨ δ + N ≤ (L:ℝ))
    (e : Kummer.Estimate.bounded (F-U) (B-S)) (r : Fin L → κ) (c : Fin L → ι) :
    ‖(((D:ℂ) • F).submatrix r c).det‖ ≤ exp (expense L (B+1+Y) - δ*S) := by
  have t : ‖(D:ℂ)‖ ≤ exp Y := by simpa using a
  by_cases p : δ*S ≤ 0
  · have l (i j) : ‖(((D:ℂ) • F).submatrix r c) i j‖ ≤ exp (B+1+Y) := by
      rw [submatrix_apply,Matrix.smul_apply,smul_eq_mul,norm_mul,Real.exp_add,mul_comm]
      exact mul_le_mul ((b _ _).trans (Real.exp_le_exp.mpr (by linarith))) t
        (norm_nonneg _) (Real.exp_pos _).le
    refine (Kummer.Estimate.det_coarse l).trans (Real.exp_le_exp.mpr ?_)
    rw [Fintype.card_fin]
    linarith only [p]
  have d := d.resolve_left (by intro y; simp [y] at p)
  have p : 0 ≤ S := le_of_not_gt (fun t => p (mul_nonpos_of_nonneg_of_nonpos q t.le))
  have m := Kummer.Estimate.scale t (read_low p b e)
  have w : N ≤ L := by exact_mod_cast ((le_add_of_nonneg_left q).trans d)
  have h := (Kummer.Estimate.minor_defect (d:=L-N) r c m (by omega)).det_bound p
  rw [Fintype.card_fin,Nat.cast_sub w] at h
  exact h.trans (Real.exp_le_exp.mpr (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
    (le_sub_iff_add_le.mpr d) p)))

end LogMatrix.GlobalJet
end FeedbackProof
end
