module

public import FeedbackRates.Proofs.RowEnergy

/-!
# Rank defects with row energy bounded independently of the dimension

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

open Matrix
variable [Fintype ι] [DecidableEq ι]
  {M X E : Matrix ι ι ℂ} {Z : Matrix ι ι A}

omit [DecidableEq ι] in
theorem energy_sub [Fintype κ] (x : ι → ℂ) (c : κ ↪ ι) :
    energy (x ∘ c) ≤ energy x := by
  simpa only [energy,Finset.sum_map,Function.comp_apply] using
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖x i‖^2)
      (Finset.subset_univ (Finset.univ.map c)) (fun _ _ _ => sq_nonneg _))

omit [DecidableEq ι] in
theorem energy_restriction {τ υ : Type} [Fintype υ] (A : Matrix κ ι ℂ)
    (r : τ → κ) (c : υ ↪ ι) (i : τ) :
    energy ((A.submatrix r c).row i) ≤ energy (A.row (r i)) :=
  energy_sub _ c

theorem perturbed_piece (p : 0 ≤ K) (a : ∀ i, energy (X.row i) ≤ exp (2*B))
    (b : ∀ i, energy (E.row i) ≤ exp (2*(B-K)))
    (l : X.rank + d ≤ Fintype.card ι) (s : Finset ι) :
    ‖(combine s X E).det‖ ≤ exp (Fintype.card ι * B - d*K) := by
  by_cases f : (combine s X E).det = 0
  · rw [f,norm_zero]; positivity
  refine le_trans (volume (fun i => B-K + if i ∈ s then K else 0) ?_)
    (Real.exp_le_exp.mpr (penalty p s ((Nat.add_le_add_right (necessary_rows s f) d).trans l)))
  intro i
  change energy ((s.piecewise X.row E.row) i) ≤ _
  by_cases r : i ∈ s
  · simpa only [Finset.piecewise_eq_of_mem _ _ _ r,ite_eq_left r,sub_add_cancel] using a i
  simpa only [Finset.piecewise_eq_of_notMem _ _ _ r,ite_eq_right r,add_zero] using b i

theorem perturbed_volume (p : 0 ≤ K) (a : ∀ i, energy (X.row i) ≤ exp (2*B))
    (b : ∀ i, energy (E.row i) ≤ exp (2*(B-K)))
    (l : X.rank + d ≤ Fintype.card ι) :
    ‖(X+E).det‖ ≤ exp (Fintype.card ι * (B+log 2) - d*K) := by
  rw [expand]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun s _ => perturbed_piece p a b l s)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_add,add_comm (Fintype.card ι * B),add_sub_assoc,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem energy_packet [H.FiniteIndex] (l : G ⧸ H)
    (e : ∀ i j, IsIntegral ℤ (Z i j)) (u : Z.det ≠ 0)
    (a : ∀ g i, energy ((atPlace Z g).row i) ≤ exp (2*B))
    (p : 0 ≤ K)
    (h : ∀ g : G, (g : G ⧸ H) = l →
      ∃ X E : Matrix ι ι ℂ, atPlace Z g = X+E ∧ X.rank+d ≤ Fintype.card ι ∧
        (∀ i, energy (X.row i) ≤ exp (2*B)) ∧
        ∀ i, energy (E.row i) ≤ exp (2*(B-K))) :
    d*K ≤ H.index * (Fintype.card ι * B) + Fintype.card ι * log 2 := by
  rw [← sub_le_iff_le_add]
  apply price (integral_det e) u _ l
  · intro g w
    obtain ⟨X,E,v,q,x,y⟩ := h g w
    rw [at_det,v]
    exact (perturbed_volume p x y q).trans_eq (congrArg exp (by ring))
  intro g
  rw [at_det]
  exact uniform (a g)

end Estimate

end Kummer
end FeedbackProof
end
