module

public import FeedbackRates.Proofs.HermiteRegular

/-!
# Paying for all except the chosen embedding in a polynomial block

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

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}
variable [Fintype ι] {F : ι → ι → Block r} {Z W : Matrix ι ι ℂ}

def correct (f : Frame r x) (Z W : Matrix ι ι ℂ) : Matrix (ι × Fiber r) (ι × Fiber r) ℂ :=
  Matrix.of fun i j => if i.2 = 0 then (Z i.1 j.1 - W i.1 j.1) * f.w j.2 else 0

omit [Fintype ι] in
theorem row_rule (a : ∀ i j, acts f (F i j) (Z i j)) (W : Matrix ι ι ℂ)
    (i : ι) (j : ι × Fiber r) :
    ∑ k, f.w k * (value (unfoldBlocks F) x - correct f Z W) (i,k) j =
      W i j.1 * f.w j.2 := by
  have b := (a i j.1).read j.2
  simp only [Matrix.sub_apply,correct,of_apply,mul_sub,Finset.sum_sub_distrib]
  have q : (∑ k, f.w k * value (unfoldBlocks F) x (i,k) j) = Z i j.1 * f.w j.2 := b
  rw [q,Finset.sum_eq_single_of_mem (0 : Fiber r) (Finset.mem_univ _) (fun k _ m =>
    by simp [m]),ite_eq_left rfl,f.unit]
  ring

theorem lost {F' : Matrix (ι × Fiber r) (ι × Fiber r) ℂ} (h : ∀ i j, ∑ k, f.w k * F' (i,k) j = W i j.1 * f.w j.2) :
    F'.rank ≤ W.rank + Fintype.card ι*r := by
  classical
  let A : Matrix (ι × Fiber r) (ι × Fiber r) ℂ :=
    Matrix.of fun p q => if p.2 = 0 then W p.1 q.1 * f.w q.2 else 0
  have l : A.rank ≤ W.rank := by
    obtain ⟨u,v,k⟩ := Kummer.Estimate.factors W
    refine le_trans (Kummer.Estimate.sum_rank (τ:=Fin W.rank)
      (fun p j => if p.2 = 0 then u p.1 j else 0)
      (fun j q => v j q.1 * f.w q.2) ?_) (Fintype.card_fin _).le
    intro p q
    by_cases b : p.2 = 0 <;> simp [A,k,b,Finset.sum_mul,mul_assoc]
  let R : Matrix (ι × Fiber r) (ι × Fin r) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then
      (if p.2 = 0 then -f.w q.2.succ else if p.2 = q.2.succ then 1 else 0) else 0
  let L : Matrix (ι × Fin r) (ι × Fiber r) ℂ :=
    Matrix.of fun p q => F' (p.1,p.2.succ) q
  have e : F' = A + R * L := by
    ext p q
    rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _) (fun j _ m =>
      by simp [R,Ne.symm m])]
    obtain ⟨i,k⟩ := p
    refine Fin.cases ?_ (fun k => ?_) k
    · have t := h i q
      rw [Fin.sum_univ_succ,f.unit,one_mul] at t
      simp [A,R,L,Finset.sum_neg_distrib]
      linear_combination t
    simp [A,R,L]
  have d : (R*L).rank ≤ Fintype.card ι*r :=
    (rank_mul_le_right _ _).trans (by simpa using rank_le_card_height L)
  rw [e]
  exact (Kummer.Clock.rank_sum _ _).trans (Nat.add_le_add l d)
end Hermite
end LogMatrix
end FeedbackProof
end
