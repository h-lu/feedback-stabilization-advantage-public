module

public import FeedbackRates.Proofs.GlobalJetMinor

/-!
# A local determinant estimate with independent branch and truncation parameters

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {S R : ℝ} {x : ι → ℂ} {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {A D T E : ℕ} {δ : ℝ}
variable [Fintype κ]

def saving (T : ℕ) (B R σ : ℝ) := σ*T + B - exp σ * R

def fixedCost (N J : ℕ) (B R σ : ℝ) := σ*J + (exp σ*R - B)*N + 2*R + 2*J

def deficit (x : ι → ℂ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (T K : ℕ) (δ : ℝ) :=
  0 ≤ δ ∧ (δ = 0 ∨ δ + ((T:ℝ)+K)*(moments x V o).rank ≤ (Fintype.card ι:ℝ)*K)

theorem local_bound (j : 0 < J) (e : J ≤ M*T) (c : A*J = M*K)
    (u : (D:ℝ) ≤ exp B) (z : 0 ≤ B) (s : 0 ≤ S) (q : 0 ≤ σ)
    (b : ∀ i, (x i).re ≤ B) (l : ∀ i, ‖x i‖ ≤ R) (v : ∀ a i, ‖V a i‖ ≤ exp Y)
    (h : ∀ a, o a ≤ J) (d : deficit x V o T K δ)
    (r : Fin (Fintype.card ι * (M*K)) → sample ι κ o M)
    (w : Fin (Fintype.card ι * (M*K)) → ι × Fin (M*K)) :
    ‖(((clearing M (Fintype.card ι) A D J:ℂ) •
      grid (Casoratian.balanced J) (powers x) V o M (M*K)).submatrix r w).det‖ ≤
      exp ((Fintype.card ι:ℝ)*(M*K:ℝ) * price M (Fintype.card ι) (M*K) J B S Y -
      δ*M * (saving T B R σ * M - fixedCost (Fintype.card ι) J B R σ)) := by
  let N := Fintype.card ι
  let L := M*K
  let W := grid (Casoratian.balanced J) (powers x) V o M L
  let U := low (Casoratian.balanced J) x V o M L J (M*T)
  let H := Y+(((M:ℝ)+N)*B+budget L J M N S)
  have un : U.rank ≤ (M*T+L)*(moments x V o).rank := compressed x V h (balanced_graded j) _ _ _
  have ap : Kummer.Estimate.bounded (W-U) (H-(saving T B R σ*M-fixedCost N J B R σ)) := by
    convert accuracy (M:=M) (F:=Casoratian.balanced J) (L:=L) l v (fun i m g => branch_bound l m g i)
      q e h (fun l m al am => tile_cost s j al am) using 1
    unfold H N saving fixedCost
    push_cast
    ring
  have t : δ*M = 0 ∨ δ*M + (↑((M*T+L)*(moments x V o).rank):ℝ) ≤ (↑(N*L):ℝ) := by
    rcases d.2 with f|f
    · left; rw [f,zero_mul]
    right
    dsimp only [N,L]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α:=ℝ) M)]
  refine (determinant (clearing_le u M N A J) (global_bound b z v s j h M L)
    (mul_nonneg d.1 (Nat.cast_nonneg _)) un t ap r w).trans_eq ?_
  unfold Kummer.Estimate.expense N L price
  rw [mul_assoc (7:ℝ),← Nat.cast_mul,c]
  push_cast
  ring_nf

end LogMatrix.GlobalJet
end FeedbackProof
end
