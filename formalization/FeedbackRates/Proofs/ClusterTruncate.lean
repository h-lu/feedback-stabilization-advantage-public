module

public import FeedbackRates.Proofs.ClusterAction

/-!
# Approximating the exponential displacement on a full matrix

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Matrix Level
open Kummer.Estimate (approximates expense)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {r : ℝ} {l : Level} {T : Matrix ι κ ℤ[X]}

open Kummer.Estimate (trunc scale_le trunc_bound trunc_tail)
open Kummer.Clock (rank_sum)
variable {u : ι → ℝ} {v : κ → ℝ} {W : Matrix ι κ ℂ} {R σ Y : ℝ} {j : ℕ}

omit [Fintype ι] [Fintype κ] in
theorem act_bound (a : ∀ i, |u i| ≤ exp R) (b : ∀ j, |v j| ≤ exp R)
    (h : ∀ i j, ‖W i j‖ ≤ exp Y) (i j) :
    ‖act W u v i j‖ ≤ exp (1+R+Y) := by
  rw [act,of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Real.exp_add,Real.exp_add]
  refine mul_le_mul ((abs_sub _ _).trans ?_) (h _ _) (norm_nonneg _) (by positivity)
  linarith only [a i,b j,mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos R).le]

theorem taylor (s : 0 ≤ σ) (a : ∀ i, |u i| ≤ R) (b : ∀ j, |v j| ≤ R)
    (h : ∀ i j, ‖W i j‖ ≤ exp Y) (c : 1+R+Y ≤ B)
    (f : 1+(exp σ*R-σ*n)+Y ≤ B-K) :
    approximates (act W (exp ∘ u) (exp ∘ v)) B K (n * (act W u v).rank) := by
  let X := act W (trunc n ∘ u) (trunc n ∘ v)
  let E := act W (fun i => exp (u i) - trunc n (u i)) (fun j => exp (v j) - trunc n (v j))
  refine ⟨X,E,?_,action_rank _ _ _ _,?_,?_⟩
  · ext i j
    simp only [X,E,act,Matrix.add_apply,of_apply,Function.comp_apply]
    push_cast
    ring
  · intro i j
    exact (act_bound (u:=trunc n ∘ u) (v:=trunc n ∘ v)
      (fun i => (trunc_bound _ _).trans (Real.exp_le_exp.mpr (a i)))
      (fun j => (trunc_bound _ _).trans (Real.exp_le_exp.mpr (b j))) h i j).trans
        (Real.exp_le_exp.mpr c)
  intro i j
  exact (act_bound (u:=fun i => exp (u i) - trunc n (u i)) (v:=fun j => exp (v j) - trunc n (v j))
    (fun i => (trunc_tail s _ _).trans (Real.exp_le_exp.mpr
      (sub_le_sub (mul_le_mul_of_nonneg_left (a i) (Real.exp_pos _).le) le_rfl)))
    (fun j => (trunc_tail s _ _).trans (Real.exp_le_exp.mpr
      (sub_le_sub (mul_le_mul_of_nonneg_left (b j) (Real.exp_pos _).le) le_rfl)))
    h i j).trans (Real.exp_le_exp.mpr f)

theorem comparison.taylor_test (g : comparison x m D j) (p : short T D H)
    (e : value T x = act W (exp ∘ u) (exp ∘ v))
    (s : 0 ≤ σ) (a : ∀ i, |u i| ≤ R) (b : ∀ j, |v j| ≤ R)
    (h : ∀ i j, ‖W i j‖ ≤ exp Y) (c : 1+R+Y ≤ B)
    (f : 1+(exp σ*R-σ*n)+Y ≤ B-accuracy m D j)
    (y : charge x H D ≤ B) (bb : 0 ≤ B) (z : ℂ) (l : score B (value T z).rank ≤ D+(j:ℝ)) :
    (1-(m:ℝ)⁻¹)*(value T z).rank ≤ (n:ℝ) * (act W u v).rank := by
  rw [← Nat.cast_mul]
  exact g T H B _ z p y bb l (e.symm ▸ taylor s a b h c f)

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
