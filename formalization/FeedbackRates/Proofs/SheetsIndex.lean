module

public import FeedbackRates.Proofs.RefinedCriterion
public import FeedbackRates.Proofs.RadicalMark
public import FeedbackRates.Proofs.PacketPrice

/-!
# The number of distinct simultaneous conjugates without marking any root of unity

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

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}


variable [Fintype ρ] {f : ρ → ℝ} {r : ρ → A}

/-- Only the real radicals enter the expression whose norm will be estimated. -/
def pins (r : ρ → A) : Subgroup G where
  carrier := {g | ∀ i, g (r i) = r i}
  one_mem' := fun _ => rfl
  mul_mem' := fun h j i => by rw [AlgEquiv.mul_apply,j i,h i]
  inv_mem' := fun {g} h i => g.symm_apply_eq.mpr (h i).symm

omit [Fintype ρ] in
theorem pins_equal {g u : G} :
    (g : G ⧸ pins r) = (u : G ⧸ pins r) ↔ ∀ i, g (r i) = u (r i) := by
  rw [QuotientGroup.eq]
  change (∀ i, g.symm (u (r i)) = r i) ↔ _
  simp_rw [AlgEquiv.symm_apply_eq,eq_comm]

theorem pins_bound [NeZero b] (a : marked b f r) :
    (pins r).FiniteIndex ∧ (pins r).index ≤ b^Fintype.card ρ := by
  let F : (G ⧸ pins r) → (ρ → Roots b) := fun x i => phase (a i).1 x.out
  have e : Function.Injective F := by
    intro x y h
    have s : (x.out : G ⧸ pins r) = (y.out : G ⧸ pins r) := by
      refine pins_equal.mpr fun i => ?_
      rw [phase_eq (a i).1 x.out,phase_eq (a i).1 y.out]
      exact congrArg (fun z => scalar b z * r i) (congrFun h i)
    simpa only [QuotientGroup.out_eq'] using s
  have : Finite (G ⧸ pins r) := Finite.of_injective F e
  refine ⟨Subgroup.finiteIndex_of_finite_quotient,le_trans (Nat.card_le_card_of_injective _ e) ?_⟩
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=ρ)]
  exact Nat.pow_le_pow_left (card_rootsOfUnity _ _) _

end Sheets
end Kummer
end FeedbackProof
end
