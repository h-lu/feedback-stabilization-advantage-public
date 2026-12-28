module

public import FeedbackRates.Proofs.ClusterUniform
public import FeedbackRates.Proofs.ClockBoundary
public import FeedbackRates.Proofs.ExpApprox

/-!
# Displacement rank and divided differences of polynomial truncations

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

def act (W : Matrix ι κ ℂ) (u : ι → ℝ) (v : κ → ℝ) :=
  Matrix.of fun i j => ((u i-v j:ℝ):ℂ) * W i j

def poly (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, x^i*c i

theorem recursion (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    poly c (n+1) x = c 0 + x*poly (fun i => c (i+1)) n x := by
  rw [poly,poly,Finset.sum_range_succ',pow_zero,one_mul,add_comm,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem left_rank (u : ι → ℂ) (W : Matrix ι κ ℂ) :
    (Matrix.of (fun i j => u i * W i j)).rank ≤ W.rank := by
  classical
  have k : Matrix.of (fun i j => u i * W i j) = diagonal u * W := by
    ext i j
    rw [Matrix.diagonal_mul,of_apply]
  rw [k]
  exact rank_mul_le_right _ _

omit [Fintype ι] in
theorem right_rank (v : κ → ℂ) (W : Matrix ι κ ℂ) :
    (Matrix.of (fun i j => v j * W i j)).rank ≤ W.rank := by
  classical
  have k : Matrix.of (fun i j => v j * W i j) = W * diagonal v := by
    ext i j
    rw [mul_diagonal,of_apply,mul_comm]
  rw [k]
  exact rank_mul_le_left _ _

theorem poly_rank (W : Matrix ι κ ℂ) (u : ι → ℝ) (v : κ → ℝ)
    (n : ℕ) (c : ℕ → ℝ) :
    (act W (poly c n ∘ u) (poly c n ∘ v)).rank ≤ n * (act W u v).rank := by
  induction n generalizing c with
  | zero =>
    have h : act W (poly c 0 ∘ u) (poly c 0 ∘ v) = 0 := by ext; simp [act,poly]
    simp [h]
  | succ n ih =>
    let f := poly (fun i => c (i+1)) n
    have h : act W (poly c (n+1) ∘ u) (poly c (n+1) ∘ v) =
        Matrix.of (fun i j => (u i:ℂ)*act W (f ∘ u) (f ∘ v) i j) +
        Matrix.of (fun i j => (f (v j):ℂ)*act W u v i j) := by
      ext i j
      simp only [act,Matrix.add_apply,of_apply,Function.comp_apply,recursion,f]
      push_cast
      ring
    rw [h,Nat.succ_mul]
    exact (rank_sum _ _).trans (Nat.add_le_add ((left_rank _ _).trans (ih _)) (right_rank _ _))

theorem action_rank (W : Matrix ι κ ℂ) (u : ι → ℝ) (v : κ → ℝ) (n : ℕ) :
    (act W (trunc n ∘ u) (trunc n ∘ v)).rank ≤ n * (act W u v).rank := by
  have e : trunc n = poly (fun k => (k.factorial : ℝ)⁻¹) n := by
    ext x
    simp [trunc,poly,div_eq_mul_inv]
  rw [e]
  exact poly_rank _ _ _ _ _

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
