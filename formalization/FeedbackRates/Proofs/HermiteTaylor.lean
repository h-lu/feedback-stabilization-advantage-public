module

public import FeedbackRates.Proofs.HermiteRank
public import FeedbackRates.Proofs.ExpApprox

/-!
# A single truncated series for all orders on both sides

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}


open Kummer.Estimate (trunc)

def falling (x : ℝ) : ℕ → ℕ → ℝ
  | 0,k => x^k
  | _+1,0 => 0
  | i+1,k+1 => (k+1:ℝ) * falling x i k

theorem rise (x : ℝ) (i k : ℕ) :
    falling x i (k+1) = x * falling x i k + (i:ℝ) * falling x (i-1) k := by
  induction i generalizing k with
  | zero => simp [falling,pow_succ,mul_comm]
  | succ i ih =>
    cases k with
    | zero => cases i <;> simp [falling]
    | succ k =>
      rw [falling,falling,Nat.add_sub_cancel]
      rw [Nat.cast_succ,add_mul,one_mul]
      conv_lhs => lhs; rw [ih]
      cases i with
      | zero =>
        simp only [falling,Nat.cast_zero,Nat.cast_succ]
        ring
      | succ i =>
        simp only [Nat.add_sub_cancel,falling]
        push_cast
        ring

def cut (n : ℕ) (x y : ℝ) (i j : ℕ) :=
  ∑ k ∈ Finset.range n, falling x i k * falling y j k / k.factorial

theorem cut_next (n : ℕ) (x y : ℝ) (i j : ℕ) :
    cut (n+1) x y i (j+1) = x * cut n x y i j + (i:ℝ) * cut n x y (i-1) j := by
  unfold cut
  rw [Finset.sum_range_succ',falling.eq_2,mul_zero,zero_div,add_zero,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rise,falling.eq_3,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

theorem cut_start (n : ℕ) (x y : ℝ) (i : ℕ) :
    cut (n+i) x y i 0 = y^i * trunc n (x*y) := by
  induction i with
  | zero =>
    simp [cut,trunc,falling,mul_pow]
  | succ i ih =>
    rw [pow_succ',mul_assoc,← ih]
    unfold cut
    rw [← Nat.add_assoc,Finset.sum_range_succ',falling.eq_2,zero_mul,zero_div,
      add_zero,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [falling.eq_3,falling.eq_1,falling.eq_1,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_succ,pow_succ]
    field_simp

variable [Fintype ι] [Fintype κ] {u : ι → ℝ} {v : κ → ℝ}

def approx (n : ℕ) (u : ι → ℝ) (v : κ → ℝ) (J : ℕ) : Matrix (ι × Fin J) (κ × Fin J) ℂ :=
  Matrix.of fun p q => (cut n (u p.1) (v q.1) p.2 q.2 : ℂ)

omit [Fintype ι] in
theorem low (n : ℕ) (u : ι → ℝ) (v : κ → ℝ) (J : ℕ) : (approx n u v J).rank ≤ n := by
  refine le_trans (Kummer.Estimate.sum_rank (τ:=Fin n)
    (fun p l => (↑(falling (u p.1) p.2 l.val) : ℂ))
    (fun l q => (↑(falling (v q.1) q.2 l.val / l.val.factorial) : ℂ)) ?_)
    (Fintype.card_fin n).le
  intro p q
  rw [approx,of_apply,cut,← Fin.sum_univ_eq_sum_range,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_div_assoc,Complex.ofReal_mul]
end Hermite
end LogMatrix
end FeedbackProof
end
