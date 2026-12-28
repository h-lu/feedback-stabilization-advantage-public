module

public import FeedbackRates.Proofs.WeylAngles

/-!
# Rank of the commutation error uniformly for complex logarithms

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

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

theorem within (p : 0 < n) (a : ‖u‖ ≤ δ/2*‖theta‖*n)
    {i : Fin n} (j : Fin n) (b : i ∉ boundary n δ) :
    ‖affine u i j‖ ≤ radius δ := by
  rw [affine,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  apply (norm_add_le _ _).trans
  rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add a (mul_le_mul_of_nonneg_left (gap j b) (norm_nonneg _))).trans
  exact le_of_eq (by unfold radius; ring)

theorem mark_range (p : 0 < n) (u : ℂ) (i : Fin n) :
    ‖mark n u ^ i.val‖ ≤ exp ‖u‖ := by
  rw [mark,← Complex.exp_nat_mul]
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [Real.exp_le_exp,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast,
    ← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (norm_nonneg _)

theorem factor_range (p : 0 < n) (u : ℂ) :
    ‖(Complex.exp u - 1)/n‖ ≤ 2*exp ‖u‖ := by
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_self (norm_nonneg _) (by exact_mod_cast p : 1 ≤ (n:ℝ))).trans
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (Complex.norm_exp_le_exp_norm _)
    ((norm_one (α:=ℂ)).le.trans (Real.one_le_exp_iff.mpr (norm_nonneg _))))

def truncation (n k : ℕ) (u v : ℂ) :=
  diagonal (fun i : Fin n => mark n v ^ i.val * ((Complex.exp u-1)/n)) *
    Matrix.of (fun i j : Fin n => polynomial v k (affine u i j))

theorem truncation_rank (n k : ℕ) (u v : ℂ) : (truncation n k u v).rank ≤ k := by
  rw [truncation]
  refine (rank_mul_le_right _ _).trans ?_
  have e (i j : Fin n) : affine u i j = (u-theta*i.val)/n + theta*j.val/n := by
    unfold affine
    ring
  simp only [e]
  exact polynomial_rank (fun i : Fin n => (u-theta*i.val)/n) (fun j : Fin n =>
    theta*j.val/n) v k

theorem estimate (a : 0 < δ) (b : δ ≤ 1) :
    ∃ σ B : ℝ, 0 < σ ∧ 0 ≤ B ∧ ∀ n : ℕ, 0 < n →
      ∀ u : ℂ, ‖u‖ ≤ δ/2*‖theta‖*n → ∀ v : ℂ, ∀ k : ℕ,
      small (discrepancy n u v) (Clock.expense n k δ)
        (B * exp (‖u‖+2*‖v‖-σ*k)) := by
  obtain ⟨p,q⟩ := radius_bounds a b
  obtain ⟨σ,B,h,y,l⟩ := uniform p q
  refine ⟨σ,2*B,h,by positivity,fun n m u d v k => ?_⟩
  refine small.mono (local_small (s:=boundary n δ)
    (Y:=2*B * exp (‖u‖+2*‖v‖-σ*k)) (by positivity) (truncation_rank n k u v) ?_)
    (Nat.add_le_add_left (count n δ) k) le_rfl
  intro i e j
  have f := within m d j e
  rw [formula m v (f.trans_lt q),truncation,Matrix.diagonal_mul,of_apply,← mul_sub,
    norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul (mark_range m v i) (factor_range m u) (norm_nonneg _)
    (Real.exp_pos _).le) (l v k _ f) (norm_nonneg _) (by positivity)).trans
  rw [sub_eq_add_neg,two_mul ‖v‖,Real.exp_add,Real.exp_add,Real.exp_add]
  exact le_of_eq (by ring)

end Weyl

end Clock

end Kummer
end FeedbackProof
end
