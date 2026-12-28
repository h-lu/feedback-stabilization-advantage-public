module

public import FeedbackRates.Proofs.RadicalHeight

/-!
# Exact ranks at the positive embedding and character tables at other embeddings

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

variable {τ : Type} [Fintype τ] {s : τ → ℝ} {f : τ → A}
  {a : ι → κ → τ → ℕ} {u : ι → ℝ} {v : κ → ℝ}

theorem expRows (p : Function.Injective u) (q : Function.Injective v)
    (h : Fintype.card ι ≤ Fintype.card κ) :
    LinearIndependent ℂ (expKernel u v).row := by
  rw [Fintype.linearIndependent_iff]
  intro c e i
  have j (b : ℂ →ₗ[ℝ] ℝ) : (fun l => b (c l)) = 0 := by
    apply jets_independent (n:=0) p q (by simpa using h)
    intro y n k
    have w : ∑ l, exp (u l * v y) • (c l) = 0 := by
      have z := congrFun e y
      simpa [expKernel,Matrix.row,Finset.sum_apply,Complex.real_smul,mul_comm] using z
    have z := congrArg b w
    simpa only [jet,Nat.eq_zero_of_le_zero k,map_sum,map_smul,map_zero,smul_eq_mul,pow_zero,mul_one,one_mul,mul_comm] using z
  exact Complex.ext (congrFun (j Complex.reLm) i) (congrFun (j Complex.imLm) i)

theorem expRank (p : Function.Injective u) (q : Function.Injective v) :
    (expKernel u v).rank = min (Fintype.card ι) (Fintype.card κ) := by
  rcases le_total (Fintype.card ι) (Fintype.card κ) with l|l
  · rw [min_eq_left l]
    exact (expRows p q l).rank_matrix
  have e : (expKernel u v)ᵀ = expKernel v u := by
    ext i j
    simp [expKernel,mul_comm]
  rw [← rank_transpose,e,min_eq_right l]
  exact (expRows q p l).rank_matrix

def twistTable (n : ℕ) (s : τ → ℝ) (f : τ → A) (a : ι → κ → τ → ℕ) (g : G) :
    Matrix ι κ ℂ := Matrix.of fun i j =>
      ∏ l, (included g (f l) / exp (s l/n)) ^ a i j l

omit [Fintype ι] [Fintype κ] in
theorem unit_twist (p : 0 < n) (e : marked n s f) (g : G) (i : ι) (j : κ) :
    ‖twistTable n s f a g i j‖ = 1 := by
  rw [twistTable,of_apply,norm_prod]
  apply Finset.prod_eq_one
  intro l _
  rw [norm_pow,norm_div,conjugate_size p (e l).1,(e l).2,div_self (by simp),one_pow]

omit [Fintype ι] [Fintype κ] in
theorem twist_value (e : marked n s f) {g : G} {h : τ → ℕ} (k : sends n f h g)
    (i : ι) (j : κ) :
    twistTable n s f a g i j = primitive n ^ (∑ l, h l * a i j l) := by
  rw [twistTable,of_apply,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [inc_apply,k.2,(e l).2,mul_div_cancel_right₀ _ (by simp),pow_mul]

omit [Fintype ι] [Fintype κ] in
theorem split (w : ∀ i j, pairing n s (a i j) = u i * v j) (g : G) :
    conjugate (radicalTable f a) g = twistTable n s f a g ⊙ expKernel u v := by
  ext i j
  rw [conjugate,Matrix.map_apply,radicalTable,of_apply,map_prod,hadamard_apply,twistTable,
    expKernel,of_apply,of_apply,← w,pairing,Real.exp_sum,Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Real.exp_nat_mul,Complex.ofReal_pow,← mul_pow,div_mul_cancel₀ _ (by simp),map_pow]

theorem table_rank (e : marked n s f) (w : ∀ i j, pairing n s (a i j) = u i * v j)
    (p : Function.Injective u) (q : Function.Injective v) :
    (radicalTable f a).rank = min (Fintype.card ι) (Fintype.card κ) := by
  have k : conjugate (radicalTable f a) 1 = expKernel u v := by
    rw [split w]
    ext i j
    rw [hadamard_apply,twistTable,of_apply]
    suffices (∏ l, (included 1 (f l) / exp (s l/n)) ^ a i j l) = 1 by rw [this,one_mul]
    apply Finset.prod_eq_one
    intro l _
    rw [inc_apply,show (1 : G) (f l) = f l from rfl,(e l).2,div_self (by simp),one_pow]
  rw [← conjugate_rank _ 1,k,expRank p q]

end Estimate

end Kummer
end FeedbackProof
end
