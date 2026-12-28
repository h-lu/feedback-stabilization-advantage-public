module

public import FeedbackRates.Proofs.PhasesProduct

/-!
# Indexing the full set of embeddings of a radical field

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

namespace Phases
open Estimate (included energy)
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T J L K : ℕ} {H B Y R : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
open Sheets Estimate
variable [DecidableEq ρ] [NeZero b] {z : A} {g : (ρ → Fin b) → G}

def acts (z : A) (r : ρ → A) (g : (ρ → Fin b) → G) :=
  ∀ h j, g h (r j) = z^(h j).val*r j

omit [Fintype ρ] [DecidableEq ρ] [NeZero b] in
theorem distinct (a : marked b f r) (u : IsPrimitiveRoot z b) (e : acts z r g) :
    Function.Injective (fun h => (g h : G ⧸ pins r)) := by
  intro i j eq
  funext l
  have d := pins_equal.mp eq l
  rw [e,e] at d
  exact Fin.ext <| u.pow_inj (i l).isLt (j l).isLt (mul_right_cancel₀ (a l).1.1 d)

theorem full [Fintype (G ⧸ pins r)] (a : marked b f r)
    (u : IsPrimitiveRoot z b) (e : acts z r g) :
    Function.Bijective (fun h => (g h : G ⧸ pins r)) := by
  have inj := distinct a u e
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, le_antisymm (Fintype.card_le_of_injective _ inj) ?_⟩
  rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card]
  exact (pins_bound a).2

theorem product_orbit {x : A} (a : marked b f r) (u : IsPrimitiveRoot z b) (e : acts z r g)
    (p : ∀ s ∈ pins r, s x = x) (l : IsIntegral ℤ x) (w : x ≠ 0) :
    1 ≤ ∏ h, ‖included (g h) x‖ := by
  have : (pins r).FiniteIndex := (pins_bound a).1
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := pins r)
  refine (norm_product p l w).trans_eq <| Eq.symm ?_
  apply Fintype.prod_equiv (Equiv.ofBijective _ (full a u e))
  intro h
  simp only [inc_apply,Equiv.ofBijective_apply]
  rw [fixed_on p (QuotientGroup.out_eq' (g h : G ⧸ pins r))]

end Phases
end Kummer
end FeedbackProof
end
