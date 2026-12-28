module

public import FeedbackRates.Proofs.HermiteFrame

/-!
# Transferring nonsingularity to the enlarged polynomial matrix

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

variable [Fintype ι] [DecidableEq ι] {F : ι → ι → Block r} {Z : Matrix ι ι ℂ}

theorem nonsingular (a : Z.rank = Fintype.card ι) : IsUnit Z := by
  apply linearIndependent_row_iff_isUnit.mp
  rw [linearIndependent_iff_card_eq_finrank_span]
  exact a.symm.trans Z.rank_eq_finrank_span_row

theorem regular (a : ∀ i j, acts f (F i j) (Z i j))
    (d : Z.rank = Fintype.card ι) : (unfoldBlocks F).det ≠ 0 := by
  intro e
  obtain ⟨c,h,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  let v (i : ι) := ∑ s, f.w s * (aeval (x:ℂ) (c (i,s)))
  have l : Z *ᵥ v = 0 := by
    ext i
    have q (s : Fiber r) : ∑ j, ∑ t, (aeval (x:ℂ) (F i j s t))*aeval (x:ℂ) (c (j,t)) = 0 := by
      have u := congrArg (aeval (x:ℂ)) (congrFun k (i,s))
      simpa [mulVec,dotProduct,Fintype.sum_prod_type,unfoldBlocks] using u
    rw [mulVec,dotProduct]
    change ∑ j, Z i j * v j = 0
    simp only [v,Finset.mul_sum,← mul_assoc]
    simp_rw [← fun j t => (a i j).read t, Finset.sum_mul]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
    simp only [← Finset.mul_sum,q,mul_zero,Finset.sum_const_zero]
  have v0 := (mulVec_injective_iff_isUnit.mpr (nonsingular d)) (l.trans Z.mulVec_zero.symm)
  apply h
  funext p
  exact f.free (fun s => c (p.1,s)) (congrFun v0 p.1) p.2

theorem exact_at (a : ∀ i j, acts f (F i j) (Z i j))
    (d : Z.rank = Fintype.card ι) :
    ∃ z : ℂ, (value (unfoldBlocks F) z).rank = Fintype.card ι * (r+1) := by
  let M := unfoldBlocks F
  have b : overC M.det ≠ 0 := (Polynomial.map_ne_zero_iff cinj).mpr (regular a d)
  have e : ∃ z : ℂ, (overC M.det).eval z ≠ 0 := by
    by_contra! y
    apply b
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (Nat.cast_injective (R:=ℂ) |>.comp (Fin.val_injective (n:=(overC M.det).natDegree+1)))
      (fun _ => y _) (by simp)
  obtain ⟨z,m⟩ := e
  rw [value_det] at m
  have v : IsUnit (value M z) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr m)
  exact ⟨z,by simpa [Fiber,M] using rank_of_isUnit _ v⟩
end Hermite
end LogMatrix
end FeedbackProof
end
