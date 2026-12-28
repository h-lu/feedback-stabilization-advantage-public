module

public import FeedbackRates.Proofs.RotorComparison

/-!
# Rank budget per rotation, independent of the number of polynomial terms

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

def margin : ℝ := 1/512
def depth (N : ℕ) := ⌈margin*N⌉₊

theorem depth_limit (N : ℕ) : 512*depth N ≤ N + 512 := by
  have e : (depth N:ℝ) < margin*N + 1 :=
    Nat.ceil_lt_add_one (by unfold margin; positivity)
  have h : (512:ℝ)*depth N ≤ (N:ℝ)+512 := by unfold margin at e; linarith
  exact_mod_cast h

theorem depth_budget (y : 512*(L+2) ≤ n) (h : 0 < m) :
    512*(depth (n*m)+L+1) ≤ 2*(n*m) := by
  have a := y.trans (Nat.le_mul_of_pos_right n h)
  have b := depth_limit (n*m)
  omega

theorem quarter (y : 512*(L+2) ≤ n) (pd : 0 < d) (pm : 0 < m)
    (v : N = n*m*d) :
    4*(4*cost N d (depth (n*m)+L) margin) ≤ N^4 := by
  have A : 512*((4*d+1)*(depth (n*m)+L+1)) ≤ 10*N := by
    rw [mul_left_comm]
    calc
      _ ≤ 5*d*(2*(n*m)) := Nat.mul_le_mul (by omega) (depth_budget y pm)
      _ = 10*N := by rw [v]; ring
  have B : 512*depth N ≤ 2*N := by
    have a : n ≤ N := by
      rw [v,Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos pm pd)
    have b := depth_limit N
    omega
  have a : 16*((4*d+1)*(depth (n*m)+L+1)+2*depth N) ≤ N := by omega
  unfold cost
  change 4*(4*(N^3*((4*d+1)*(depth (n*m)+L+1)+2*depth N))) ≤ _
  exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_left (N^3) a).trans_eq (by ring))

def precision (σ : ℝ) (N : ℕ) := exp (-(σ*depth N))

theorem precision_le (N : ℕ) (h : 0 < σ) :
    precision σ N ≤ exp (-(σ*margin*N)) := by
  rw [precision,Real.exp_le_exp,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) h.le

theorem allowance_bound (h : 0 < σ) (a : 24*Y ≤ (σ*margin/2)*m) (n : ℕ) :
    (allowanceE Y n)^24 * precision σ (n*m) ≤ exp (-(σ*margin/2*(n*m:ℕ))) := by
  refine (mul_le_mul_of_nonneg_left (precision_le _ h) (by unfold allowanceE; positivity :
    0 ≤ (allowanceE Y n)^24)).trans ?_
  rw [allowanceE,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_mul]
  push_cast
  linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) n)]

theorem paid (h : 0 < σ) (a : 24*Y ≤ (σ*margin/2)*m) (w : 4 ≤ allowanceE Y n) :
    4*((allowanceE Y n)^11 * precision σ (n*m)) ≤ exp (-(σ*margin/2*(n*m:ℕ))) := by
  have u : 1 ≤ allowanceE Y n := by linarith
  have f : 0 ≤ precision σ (n*m) := (Real.exp_pos _).le
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ f) (allowance_bound h a n)
  calc
    _ ≤ allowanceE Y n*(allowanceE Y n)^11 := by gcongr
    _ = (allowanceE Y n)^12 := by ring
    _ ≤ _ := pow_le_pow_right₀ u (by norm_num)

theorem paid_base (h : 0 < σ) (a : 24*Y ≤ (σ*margin/2)*b) (w : 4 ≤ allowanceE Y n)
    (j : (N:ℝ) ≤ allowanceE Y n) (v : N = n*b) :
    (N:ℝ)^4*((N:ℝ)^4*((allowanceE Y n)^4*(4*((allowanceE Y n)^11*precision σ (n*b))))) ≤
      exp (-(σ*margin/2*N)) := by
  rw [v] at j ⊢
  have u : 0 ≤ allowanceE Y n := (Nat.cast_nonneg _).trans j
  have f : 0 ≤ precision σ (n*b) := (Real.exp_pos _).le
  calc
    _ ≤ (allowanceE Y n)^4*((allowanceE Y n)^4*((allowanceE Y n)^4*
          (allowanceE Y n*((allowanceE Y n)^11*precision σ (n*b))))) := by gcongr
    _ = (allowanceE Y n)^24*precision σ (n*b) := by ring
    _ ≤ _ := allowance_bound h a n

end Kummer.Clock.Rotor
end FeedbackProof
end
