module

public import FeedbackRates.Proofs.HilbertKernel

/-!
# Low rank correction at accuracy exceeding any fixed exponential rate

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

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


theorem bounded_level (p : 0 < n) (u : ℂ) (i : Fin n) : ‖level u i‖ ≤ ‖u‖ := by
  have h : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
  rw [level,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast,← mul_div_assoc,
    div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

def stencil (n k : ℕ) (z u : ℂ) :=
  diagonal (fun i : Fin n => -u*z^i.val) *
  (Matrix.of fun i j : Fin n => series k (level u i - level u j)) *
  diagonal (fun j : Fin n => (z^j.val)⁻¹)

theorem rank_stencil (n k : ℕ) (z u : ℂ) : (stencil n k z u).rank ≤ k := by
  unfold stencil
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    (by simpa only [sub_eq_add_neg] using rank_series (level (n:=n) u) (fun j : Fin n => -level u j) k))

theorem remainder (p : 0 < n) (a : ‖z‖ = 1) (u : ℂ) (k : ℕ) (s : 0 ≤ σ) :
    small (kernel n (z * Complex.exp (u/n)) - kernel n z - scalarMatrix n u)
      k (‖u‖ * exp (exp σ * (2*‖u‖) - σ*k)) := by
  refine ⟨_,rank_stencil n k z u,fun i j => ?_⟩
  rw [conjugation p a,stencil,Matrix.mul_diagonal,Matrix.diagonal_mul,of_apply,
    show -u*z^i.val * series k (level u i - level u j) * (z^j.val)⁻¹ =
      -u * (z^i.val/z^j.val) * series k (level u i - level u j) by ring,
    ← mul_sub,norm_mul,norm_mul,norm_div,norm_pow,norm_pow,a,one_pow,one_pow,
    div_one,mul_one,norm_neg]
  refine mul_le_mul_of_nonneg_left ((error s _ _).trans
    (Real.exp_le_exp.mpr (sub_le_sub ?_ le_rfl))) (norm_nonneg _)
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (bounded_level p _ _) (bounded_level p _ _))) (Real.exp_pos _).le

theorem accuracy (p : 0 < n) (s : 0 ≤ σ) (u : ℂ) (c : exp σ * (2*‖u‖) ≤ n)
    (d : (B+2)*n ≤ σ*k) (a : ‖z‖ = 1) :
    small (kernel n (z * Complex.exp (u/n)) - kernel n z - scalarMatrix n u) k
      (exp (-(B*n))) := by
  have q := le_mul_of_one_le_left (by positivity : 0 ≤ 2*‖u‖) (Real.one_le_exp s)
  have h : ‖u‖ ≤ exp n := by linarith [Real.add_one_le_exp n,norm_nonneg u]
  apply (remainder p a u k s).mono le_rfl
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [c,d]

end Hilbert
end Kummer
end FeedbackProof
end
