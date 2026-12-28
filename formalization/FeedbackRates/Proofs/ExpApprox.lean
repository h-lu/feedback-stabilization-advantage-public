module

public import FeedbackRates.Proofs.RankHeight
public import FeedbackRates.Proofs.JetBounds

/-!
# Exponential kernels of low numerical rank and their twists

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

def trunc (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, x^i / i.factorial

theorem trunc_bound (x : ℝ) (n : ℕ) : |trunc n x| ≤ exp |x| := by
  have t := exponential |x|
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_div,abs_pow,Nat.abs_cast]
  exact (t.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq t.tsum_eq

theorem trunc_tail {σ : ℝ} (p : 0 ≤ σ) (x : ℝ) (n : ℕ) :
    |exp x - trunc n x| ≤ exp (exp σ * |x| - σ*n) := by
  have h := (hasSum_nat_add_iff' n).mpr (exponential x)
  have t := (hasSum_nat_add_iff' n).mpr (exponential (exp σ*|x|))
  have b (i : ℕ) : exp (σ*n) * |x^(i+n) / ((i+n).factorial:ℝ)| ≤
      (exp σ*|x|)^(i+n) / ((i+n).factorial:ℝ) := by
    rw [abs_div,abs_pow,Nat.abs_cast,mul_pow,← Real.exp_nat_mul,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) i])) (by positivity))
        (by positivity)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  have q : 0 ≤ trunc n (exp σ*|x|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (sub_le_self _ q)
  rw [← abs_of_pos (Real.exp_pos (σ*n)),← abs_mul,abs_le]
  have u := h.mul_left (exp (σ*n))
  have j (i : ℕ) : |exp (σ*n) * (x^(i+n) / ((i+n).factorial:ℝ))| ≤
      (exp σ*|x|)^(i+n) / ((i+n).factorial:ℝ) := by
    rw [abs_mul,Real.abs_exp]
    exact b i
  exact ⟨neg_le.mp (hasSum_le (fun i => (neg_le_abs _).trans (j i)) u.neg t),
    hasSum_le (fun i => (le_abs_self _).trans (j i)) u t⟩

def expKernel (x : ι → ℝ) (y : κ → ℝ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => (exp (x i*y j) : ℂ)

def expTaylor (x : ι → ℝ) (y : κ → ℝ) (n : ℕ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => (trunc n (x i*y j) : ℂ)

omit [Fintype ι] in
theorem taylor_rank (x : ι → ℝ) (y : κ → ℝ) (n : ℕ) : (expTaylor x y n).rank ≤ n := by
  refine le_trans (sum_rank (τ:=Fin n)
    (fun i l => (↑(x i ^ l.val) : ℂ))
    (fun l j => (↑(y j ^ l.val / l.val.factorial) : ℂ)) ?_) (Fintype.card_fin n).le
  intro i j
  rw [expTaylor,of_apply,trunc,← Fin.sum_univ_eq_sum_range,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow,mul_div_assoc,Complex.ofReal_mul]

omit [Fintype ι] in
theorem approximate {σ : ℝ} (p : 0 ≤ σ) {x : ι → ℝ} {y : κ → ℝ}
    (h : ∀ i j, exp σ * |x i * y j| ≤ B) (n : ℕ) :
    approximates (expKernel x y) B (σ*n) n := by
  refine ⟨expTaylor x y n,expKernel x y - expTaylor x y n,(add_sub_cancel _ _).symm,
    taylor_rank _ _ _,?_,?_⟩
  · intro i j
    rw [expTaylor,of_apply,Complex.norm_real,Real.norm_eq_abs]
    exact (trunc_bound _ _).trans (Real.exp_le_exp.mpr
      ((le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp p)).trans (h i j)))
  intro i j
  rw [Matrix.sub_apply,expKernel,expTaylor,of_apply,of_apply,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact (trunc_tail p _ _).trans (Real.exp_le_exp.mpr (sub_le_sub (h i j) le_rfl))

theorem twist {σ : ℝ} (p : 0 ≤ σ) {x : ι → ℝ} {y : κ → ℝ}
    (h : ∀ i j, exp σ * |x i * y j| ≤ B) (n : ℕ) (e : bounded X Y) :
    approximates (X ⊙ expKernel x y) (Y+B) (σ*n) (X.rank*n) :=
  hadamard_close e (approximate p h n)

end Estimate

end Kummer
end FeedbackProof
end
