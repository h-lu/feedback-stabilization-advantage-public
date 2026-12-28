module

public import FeedbackRates.Proofs.VolumeFactor

/-!
# Changing a weighted presentation on a small set of eigenvalues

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

namespace Window
variable {X : Type}

open Matrix Estimate
variable [Fintype X] [DecidableEq X] {C B Y : ℝ}

variable {M U V : Matrix X X ℂ} {w : X ⊕ X → ℝ} {a : X → ℂ} {K : ℝ}

def model (M : Matrix X X ℂ) (w : X ⊕ X → ℝ) :=
  adjust (present M) w

theorem positive (M : Matrix X X ℂ) (w : X ⊕ X → ℝ) : 0 < content (model M w) := by
  apply lt_of_lt_of_le _ (gram_lower _ Function.Embedding.inl)
  have e : (model M w).submatrix id Function.Embedding.inl =
      diagonal (fun i => (exp (w (.inl i)):ℂ)) := by
    ext i j
    change (1:Matrix X X ℂ) i j * (exp (w (.inl j)):ℂ) = _
    simp [Matrix.one_apply,Matrix.diagonal_apply]
    split <;> simp_all
  rw [e,det_diagonal,norm_prod]
  simp only [Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
  rw [← Real.exp_sum]
  positivity

def first (U : Matrix X X ℂ) (w : X ⊕ X → ℝ) (t : ℝ) : Matrix (X ⊕ X) X ℂ :=
  Matrix.of (fun i j => Sum.elim (fun x => (exp (t-w i):ℂ) * U x j) (fun _ => 0) i)

def last (V : Matrix X X ℂ) (a : X → ℂ) (w : X ⊕ X → ℝ) (t : ℝ) :
    Matrix X (X ⊕ X) ℂ :=
  Matrix.of fun i j => Sum.elim (fun _ => 0) (fun x =>
    (exp (-t):ℂ) * (a i * V i x) * (exp (w j):ℂ)) j

theorem factor_first (M U : Matrix X X ℂ) (w : X ⊕ X → ℝ) (t : ℝ) :
    model M w * first U w t = (exp t:ℂ) • U := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [model,adjust,present,first,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    mul_zero,Finset.sum_const_zero,add_zero,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.smul_apply,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,add_sub_cancel]

theorem correction (M U V : Matrix X X ℂ) (a : X → ℂ) (w : X ⊕ X → ℝ) (t : ℝ) :
    model (M+U*diagonal a*V) w = model M w + model M w * first U w t * last V a w t := by
  rw [factor_first]
  ext i j
  cases j with
  | inl j =>
    simp [model,adjust,present,Matrix.mul_apply,last]
  | inr j =>
    rw [Matrix.add_apply,Matrix.mul_apply]
    change (M i j + (U*diagonal a*V) i j) * (exp (w (.inr j)):ℂ) = M i j * _ + _
    rw [add_mul,Matrix.mul_apply,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,last,Matrix.of_apply,
      Sum.elim_inr,Real.exp_neg,Complex.ofReal_inv]
    have e : (exp t:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
    field_simp

theorem first_energy (h : balanced U (-Y)) (b : ∀ i, |w i| ≤ K) (i : X ⊕ X) :
    energy ((first U w (Y-K)).row i) ≤ 1 := by
  cases i with
  | inr i => simp [first,energy]
  | inl i =>
    change energy (fun j => (exp (Y-K-w (.inl i)):ℂ) * U.row i j) ≤ 1
    rw [energy_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,h.row_eq,sq,
      ← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    linarith [(abs_le.mp (b (.inl i))).1]

theorem last_energy (h : balanced V Y) (b : ∀ i, |w i| ≤ K) {f : X → ℝ}
    (v : ∀ i, ‖a i‖ ≤ exp (f i - 2*K)) (i : X) :
    energy ((last V a w (Y-K)).row i) ≤ exp (2 * f i) := by
  have t : energy ((last V a w (Y-K)).row i) =
      ∑ j, ‖(exp (-(Y-K)):ℂ) * (a i * V i j) * (exp (w (.inr j)):ℂ)‖^2 := by
    rw [energy,Fintype.sum_sum_type]
    simp [last]
  rw [t]
  calc
    _ ≤ ∑ j, (exp (-(Y-K)) * (exp (f i-2*K)*‖V i j‖) * exp K)^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,Real.abs_exp,Real.abs_exp]
      gcongr
      · exact v i
      exact (abs_le.mp (b _)).2
    _ = (exp (-(Y-K))*exp (f i-2*K)*exp K)^2 * energy (V.row i) := by
      rw [energy,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by rw [Matrix.row_apply]; ring)
    _ = exp (2*f i) := by
      rw [h.row_eq,← Real.exp_add,← Real.exp_add,sq,← Real.exp_add,← Real.exp_add]
      congr 1
      ring

end Window

end Kummer
end FeedbackProof
end
