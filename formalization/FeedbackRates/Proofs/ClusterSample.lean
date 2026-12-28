module

public import FeedbackRates.Proofs.ClusterRule

/-!
# Joint attainment of the two ranks on a finite integer grid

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

open Patch LogTest
variable {q : Query} {t : Fin 4 → ℝ} {a : ι → Cell} {b : κ → Cell}
variable {F : Matrix ι κ ℤ[X]} {L : ℕ} {U : ℝ}

theorem minor_receipt (t : ∀ i j, (T i j).natDegree ≤ D) (z : ℂ) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ Fintype.card κ * D ∧
      ∀ w : ℂ, (overC p).eval w ≠ 0 → (value T z).rank ≤ (value T w).rank := by
  obtain ⟨i,j,h⟩ := nonzero_minor T z
  refine ⟨_,h,(det_degree (T.submatrix i j) (D:=D) (fun _ _ => t _ _)).trans ?_,?_⟩
  · rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (value T z).rank_le_card_width
  intro w b
  rw [value_det] at b
  have f : IsUnit ((value T w).submatrix i j) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr b)
  have l := (value T w).rank_submatrix_le i j
  rwa [rank_of_isUnit _ f,Fintype.card_fin] at l

theorem sample (t : ∀ i j, (T i j).natDegree ≤ D)
    (f : ∀ i j, (F i j).natDegree ≤ D) (z : ℂ) :
    ∃ n : ℕ, n ≤ 2*(Fintype.card κ*D) ∧
      (value T z).rank+(value F z).rank ≤ (value T n).rank+(value F n).rank := by
  obtain ⟨p,u,v,w⟩ := minor_receipt t z
  obtain ⟨q,a,b,c⟩ := minor_receipt f z
  let N := 2*(Fintype.card κ*D)
  have h : overC (p*q) ≠ 0 := (Polynomial.map_ne_zero_iff cinj).mpr (mul_ne_zero u a)
  have l : ∃ i : Fin (N+1), (overC (p*q)).eval (i.val:ℂ) ≠ 0 := by
    by_contra! e
    apply h
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      ((Nat.cast_injective (R:=ℂ)).comp (Fin.val_injective (n:=N+1))) e
    rw [degree_over,Fintype.card_fin]
    unfold N
    have y := natDegree_mul_le (p:=p) (q:=q)
    omega
  obtain ⟨i,g⟩ := l
  rw [overC,Polynomial.map_mul,eval_mul] at g
  exact ⟨i.val,Nat.le_of_lt_succ i.isLt,Nat.add_le_add
    (w _ (left_ne_zero_of_mul g)) (c _ (right_ne_zero_of_mul g))⟩

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
