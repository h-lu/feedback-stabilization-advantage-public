module

public import FeedbackRates.Proofs.KummerFinite

/-!
# An absolute bound for the number of packets of markings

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

def fix (n : ℕ) (r : ι → A) : Subgroup G where
  carrier := {g | cycl n g ∧ ∀ i, g (r i) = r i}
  one_mem' := ⟨fun _ _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨c,e⟩ ⟨d,f⟩
    exact ⟨fun z u => by rw [AlgEquiv.mul_apply,d _ u,c _ u],
      fun i => by rw [AlgEquiv.mul_apply,f,e]⟩
  inv_mem' := by
    rintro g ⟨c,e⟩
    exact ⟨fun z u => g.symm_apply_eq.mpr (c _ u).symm,fun i => g.symm_apply_eq.mpr (e i).symm⟩

theorem cycl_of_primitive [NeZero n] (g : G) (l : (z:ℂ) = primitive n) (e : g z = z) :
    cycl n g := by
  intro y hy
  have p : (y:ℂ)^n = 1 := by rw [← IntermediateField.coe_pow,hy]; rfl
  obtain ⟨u,_,h⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one p
  have w : z ^ u = y := Subtype.ext (by rw [IntermediateField.coe_pow,l]; exact h)
  rw [← w,map_pow,e]

variable [Fintype ι]

theorem fix_index [NeZero n] (d : marked n t r) :
    (fix n r).FiniteIndex ∧ (fix n r).index ≤ n^(Fintype.card ι + 1) := by
  obtain ⟨z,l,w⟩ := primitive_lift (NeZero.pos n)
  let F : (G ⧸ fix n r) → (ι → Roots n) × Roots n := fun a =>
    let g := a.out
    (fun i => phase (d i).1 g,rootsOfUnity.mkOfPowEq (g z) (by rw [← map_pow,w,map_one]))
  have i : Function.Injective F := by
    intro a b h
    have e : a.out z = b.out z := congrArg (fun p => scalar n p.2) h
    have f : ∀ i, a.out (r i) = b.out (r i) := by
      intro j
      rw [phase_eq (d j).1 a.out,phase_eq (d j).1 b.out]
      rw [show phase (d j).1 a.out = phase (d j).1 b.out from congrArg (fun p => p.1 j) h]
    have v : a.out⁻¹ * b.out ∈ fix n r :=
      ⟨cycl_of_primitive _ l (a.out.symm_apply_eq.mpr e.symm),
       fun j => a.out.symm_apply_eq.mpr (f j).symm⟩
    simpa only [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr v
  have : Finite (G ⧸ fix n r) := Finite.of_injective _ i
  refine ⟨Subgroup.finiteIndex_of_finite_quotient,le_trans (Nat.card_le_card_of_injective _ i) ?_⟩
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α:=ι),← pow_succ]
  exact Nat.pow_le_pow_left (card_rootsOfUnity _ _) _

def lock (H : Subgroup G) (n : ℕ) (r : ι → A) : Subgroup G := H ⊓ fix n r

theorem lock_index (H : Subgroup G) [H.FiniteIndex] [NeZero n] (d : marked n t r) :
    (lock H n r).FiniteIndex ∧ (lock H n r).index ≤ H.index*n^(Fintype.card ι + 1) := by
  have i := (fix_index d).1
  exact ⟨by unfold lock; infer_instance,Subgroup.index_inf_le.trans
    (Nat.mul_le_mul_left _ (fix_index d).2)⟩

end Kummer
end FeedbackProof
end
