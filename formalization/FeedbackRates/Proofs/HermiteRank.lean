module

public import FeedbackRates.Proofs.HermiteUnique
public import FeedbackRates.Proofs.MatrixFactors

/-!
# Full column multiplicities and independence of mixed jets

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

variable [Fintype ι] [Fintype κ] {u : ι → ℝ} {v : κ → ℝ}

def table (u : ι → ℝ) (v : κ → ℝ) (J : ℕ) : Matrix (ι × Fin J) (κ × Fin J) ℂ :=
  Matrix.of fun p q => (entry (u p.1) (v q.1) p.2 q.2 : ℂ)

theorem independent {c : ι × Fin J → ℝ} (d : Function.Injective u) (g : Function.Injective v)
    (a : Fintype.card ι ≤ Fintype.card κ)
    (e : ∀ b j, ∑ p, c p * entry (u p.1) (v b) p.2 (j : Fin J) = 0) : c = 0 := by
  classical
  let I := (Finset.univ (α:=ι)) ×ˢ Finset.range J
  let Y := Finset.univ.image v
  let f (p : ι × ℕ) := if l : p.2 < J then c (p.1,⟨p.2,l⟩) else 0
  have s (p) : p ∈ I ↔ p.2 < J := by simp [I]
  have h : lowers I := by
    intro p w k
    have a := (s p).mp w
    rw [s]
    exact Nat.sub_lt_of_lt a
  have z : support I f := fun p l => dite_eq_right (mt (s p).mpr l)
  funext p
  have k : 0 < J := Nat.zero_lt_of_lt p.2.isLt
  have b (x) (l : x ∈ Y) (j) (w : j ≤ J-1) : total I u f j x = 0 := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp l
    have t := e r ⟨j,by omega⟩
    rw [Fintype.sum_prod_type] at t
    rw [total,Finset.sum_product]
    refine Eq.trans ?_ t
    apply Finset.sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [f, j.isLt]
  have d' : I.card ≤ (J-1)*Y.card+Y.card := by
    rw [← Nat.succ_mul,show (J-1).succ = J by omega,Finset.card_product,Finset.card_range,
      Finset.card_univ,Finset.card_image_of_injective _ g,Finset.card_univ,mul_comm]
    exact Nat.mul_le_mul_left _ a
  have t := vanishing d h z (Finset.Subset.refl Y) (fun x l => b _ l 0 (by omega))
    b d' (p.1,p.2.val)
  simpa [f] using t

theorem full (d : Function.Injective u) (g : Function.Injective v)
    (a : Fintype.card ι ≤ Fintype.card κ) :
    (table u v J).rank = Fintype.card ι * J := by
  have h : LinearIndependent ℂ (table u v J).row := by
    rw [Fintype.linearIndependent_iff]
    intro c e i
    have j (b : ℂ →ₗ[ℝ] ℝ) : (fun l => b (c l)) = 0 := by
      apply independent d g a
      intro r k
      have w : ∑ l, entry (u l.1) (v r) l.2 k • (c l) = 0 := by
        simpa [table,Matrix.row,Finset.sum_apply,Complex.real_smul,mul_comm]
          using congrFun e (r,k)
      have z := congrArg b w
      simpa only [map_sum,map_smul,map_zero,smul_eq_mul,mul_comm] using z
    exact Complex.ext (congrFun (j Complex.reLm) i) (congrFun (j Complex.imLm) i)
  simpa using h.rank_matrix
end Hermite
end LogMatrix
end FeedbackProof
end
