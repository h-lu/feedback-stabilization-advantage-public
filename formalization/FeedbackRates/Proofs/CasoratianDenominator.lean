module

public import FeedbackRates.Proofs.CasoratianCost

/-!
# One denominator for the whole rational sampling matrix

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
variable {A D : ℕ} {S R : ℝ}

def clearing (M N A D J : ℕ) := D^(M+N) * A.lcmUpto^J

theorem clearing_pos (z : 0 < D) (M N A J : ℕ) :
    0 < clearing M N A D J :=
  Nat.mul_pos (pow_pos z _) (pow_pos (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)) _)

theorem clearing_le (z : (D:ℝ) ≤ exp B) (M N A J : ℕ) :
    (clearing M N A D J:ℝ) ≤ exp (((M:ℝ)+N)*B+7*A*J) := by
  rw [clearing,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.exp_add,
    ← Nat.cast_add,Real.exp_nat_mul,mul_comm (7*(A:ℝ)),Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) z _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Kummer.Hilbert.lcm_bound _) _)
    (by positivity) (by positivity)

theorem extend (h : m ≤ n) {z : ℂ} (u : (D:ℂ)^m * z ∈ integral) :
    (D:ℂ)^n * z ∈ integral := by
  have a : (D:ℂ) ∈ integral := ⟨D,by simp⟩
  rw [← Nat.sub_add_cancel h,pow_add,mul_assoc]
  exact integral.mul_mem (integral.pow_mem a _) u

theorem entries (a : L ≤ A * J) (h : ∀ u, o u ≤ J)
    (p : ∀ i, (D:ℂ)*powers t i ∈ integral) (v : ∀ u i, V u i ∈ integral)
    (r : sample ι κ o M) (c : ι × Fin L) :
    (clearing M (Fintype.card ι) A D J:ℂ) * grid (balanced J) (powers t) V o M L r c ∈
      integral := by
  obtain ⟨m,u,k⟩ := r
  obtain ⟨i,l⟩ := c
  have b := balanced_clear (l.isLt.trans_le a) m.val k
  have y := integral.pow_mem (p i) m.val
  rw [mul_pow] at y
  have x := integral.mul_mem
    (integral.mul_mem (extend m.isLt.le y) (v u i)) (extend (k.isLt.le.trans (h u)) b)
  convert x using 1
  simp only [clearing,Nat.cast_mul,Nat.cast_pow,grid,of_apply]
  ring

def budget (L J M N : ℕ) (S : ℝ) :=
  (1+S)*L + J*(exp (-S)*((M:ℝ)+N)+J)+J

theorem tile_cost (s : 0 ≤ S) (j : 0 < J) (b : k < L) (a : m < M+N) :
    small J (budget L J M N S) (taylor (m:ℂ) (balanced J k)) := by
  intro i h
  refine (balanced_bound s j _ _ i h).trans (Real.exp_le_exp.mpr ?_)
  unfold budget
  rw [← Nat.cast_add]
  gcongr

omit [Fintype ι] in
theorem log_bound (b : ∀ i, |t i| ≤ B) (m : ℕ) (a : m < M+N) (i : ι) :
    |t i*m| ≤ ((M:ℝ)+N)*B := by
  rw [abs_mul,Nat.abs_cast,mul_comm,← Nat.cast_add]
  exact mul_le_mul (Nat.cast_le.mpr a.le) (b i) (abs_nonneg _) (Nat.cast_nonneg _)

theorem grid_bound (b : ∀ i, |t i| ≤ B) (v : ∀ u i, ‖V u i‖ ≤ exp Y)
    (s : 0 ≤ S) (j : 0 < J) (h : ∀ u, o u ≤ J) (M L : ℕ) :
    Kummer.Estimate.bounded (grid (balanced J) (powers t) V o M L)
      (Y+(((M:ℝ)+Fintype.card ι)*B+budget L J M (Fintype.card ι) S)) := by
  rintro ⟨m,u,k⟩ ⟨i,l⟩
  simp only [grid,of_apply,powers,norm_mul,← Complex.ofReal_pow,← Real.exp_nat_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  rw [mul_comm _ ‖V u i‖,mul_assoc,Real.exp_add,Real.exp_add]
  have a := log_bound b m.val m.isLt i
  rw [mul_comm (t i)] at a
  exact mul_le_mul (v u i) (mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans a))
    (tile_cost s j l.isLt m.isLt _ (k.isLt.trans_le (h _))) (norm_nonneg _)
      (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le

end LogMatrix.Casoratian
end FeedbackProof
end
