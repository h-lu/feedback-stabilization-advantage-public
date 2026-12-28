module

public import FeedbackRates.Proofs.GlobalJetBranches

/-!
# Integer specializations for the extra complex direction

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

variable [Fintype κ] {V : Matrix κ ι ℂ} {o : κ → ℕ}
open Spectrum.Cluster (square left_rank)
open Patch (linear Cell coordinate cone)

theorem specialize (Z : Matrix κ ι ℂ[X]) (h : ∀ i j, (Z i j).natDegree ≤ J)
    (W : ℂ → Matrix κ ι ℂ) (e : ∀ z, W z = Z.map (evalRingHom (z:ℂ))) (x : ℂ) :
    ∃ n : ℕ, n ≤ Fintype.card ι * J ∧ (W x).rank ≤ (W n).rank := by
  obtain ⟨i,j,p⟩ := square (W x)
  let F := (Z.submatrix i j).det
  have w (y : ℂ) : F.eval (y:ℂ) = ((W y).submatrix i j).det := by
    rw [e y]
    exact RingHom.map_det (evalRingHom (y:ℂ)) (Z.submatrix i j)
  have u : F ≠ 0 := by
    intro eq
    apply p
    rw [← w,eq,eval_zero]
  let L := Fintype.card ι * J
  have a : ∃ y : Fin (L+1), F.eval (y.val:ℂ) ≠ 0 := by
    by_contra! c
    apply u
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      ((Nat.cast_injective (R:=ℂ)).comp (Fin.val_injective (n:=L+1))) c
    rw [Fintype.card_fin]
    refine Nat.lt_succ_of_le ((minor_degree (Z.submatrix i j) (J:=J)
      (fun _ _ => h _ _)).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (W x).rank_le_card_width
  obtain ⟨n,g⟩ := a
  rw [w] at g
  have f := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr g)
  have l := (W n.val).rank_submatrix_le i j
  rw [rank_of_isUnit _ f,Fintype.card_fin] at l
  exact ⟨n.val,Nat.le_of_lt_succ n.isLt,l⟩

theorem affine_sample (V : Matrix κ ι ℂ) (h : ∀ u, o u ≤ J) (a b : ι → ℂ) (x : ℂ) :
    ∃ n : ℕ, n ≤ Fintype.card ι * J ∧
      (moments (fun i => a i+b i*x) V o).rank ≤
      (moments (fun i => a i+b i*n) V o).rank := by
  let Z : Matrix (Σ u, Fin (o u)) ι ℂ[X] := .of fun ⟨u,k⟩ i =>
    C (V u i) * (C (a i:ℂ) + C (b i:ℂ) * X)^k.val
  apply specialize Z _ (fun z => moments (fun i => a i+b i*z) V o)
  · intro z
    ext ⟨u,k⟩ i
    simp [Z,moments]
  rintro ⟨u,k⟩ i
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  have y : (C (a i:ℂ)+C (b i:ℂ)*X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X.le))
  exact (Nat.mul_le_mul_left _ y).trans (by rw [mul_one]; exact k.isLt.le.trans (h u))



end LogMatrix.GlobalJet
end FeedbackProof
end
