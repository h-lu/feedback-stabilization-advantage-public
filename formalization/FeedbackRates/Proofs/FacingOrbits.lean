module

public import FeedbackRates.Proofs.FacingPackets
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# Primitive rotations and all their lifts to the rational algebraic closure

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

namespace Facing
open Matrix Estimate Clock Transfer
variable {B K Y δ ε : ℝ} {z w : A} {r : ι → A} {t : ι → ℝ}
variable {Z : Sq A m} {τ g : G}


theorem primitive_at (p : 0 < n) (a : (z:ℂ) = primitive n) : IsPrimitiveRoot z n := by
  have e : IsPrimitiveRoot (included 1 z) n := by
    change IsPrimitiveRoot (z:ℂ) n
    rw [a]
    exact is_primitive p
  exact e.of_map_of_injective (included 1).injective

theorem turn (p : 0 < n) (a : IsPrimitiveRoot z n) (e : IsPrimitiveRoot w n) :
    ∃ g : G, g z = w := by
  apply IsConjRoot.exists_algEquiv
  rw [isConjRoot_def,← Polynomial.cyclotomic_eq_minpoly_rat e p,
    ← Polynomial.cyclotomic_eq_minpoly_rat a p]

theorem coset_eq {f : G} :
    (g : G ⧸ MulAction.stabilizer G z) = (f : G ⧸ MulAction.stabilizer G z) ↔
      g z = f z := by
  rw [QuotientGroup.eq,MulAction.mem_stabilizer_iff]
  change g.symm (f z) = z ↔ _
  rw [g.symm_apply_eq,eq_comm]

theorem orbit_bound (p : 0 < n) (a : IsPrimitiveRoot z n) :
    (MulAction.stabilizer G z).index ≤ n.totient := by
  have u (g : G) : g z ∈ primitiveRoots n A :=
    (mem_primitiveRoots p).mpr (a.map_of_injective g.injective)
  let f (j : G ⧸ MulAction.stabilizer G z) : ↥(primitiveRoots n A) := ⟨_,u j.out⟩
  have y : Function.Injective f := by
    intro j k v
    have e := coset_eq.mpr (show j.out z = k.out z from congrArg Subtype.val v)
    rwa [QuotientGroup.out_eq',QuotientGroup.out_eq'] at e
  rw [Subgroup.index_eq_card]
  refine (Nat.card_le_card_of_injective f y).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,a.card_primitiveRoots]

theorem short_turn (p : 0 < n) (a : IsPrimitiveRoot z n) (l : d*d ∣ n)
    (b : IsPrimitiveRoot w d) : IsPrimitiveRoot (z*w) n := by
  have u : 0 < d := Nat.pos_of_dvd_of_pos ((dvd_mul_right d d).trans l) p
  have y : ∀ k, d ∣ k → w^k = 1 := by
    rintro _ ⟨k,rfl⟩
    rw [pow_mul,b.pow_eq_one,one_pow]
  refine ⟨by rw [mul_pow,a.pow_eq_one,y _ ((dvd_mul_right d d).trans l),mul_one],?_⟩
  intro k h
  have r : d ∣ k := by
    apply Nat.dvd_of_mul_dvd_mul_left u
    apply l.trans
    apply a.dvd_of_pow_eq_one
    have e := congrArg (fun s : A => s^d) h
    rw [← pow_mul,mul_comm k,mul_pow,pow_mul w,b.pow_eq_one,one_pow,mul_one,one_pow] at e
    exact e
  rw [mul_pow,y _ r,mul_one] at h
  exact a.dvd_of_pow_eq_one _ h

theorem count (p : 0 < n) (a : IsPrimitiveRoot z n) (l : d ∣ n) :
    Fintype.card ↥(primitiveRoots d A) = d.totient := by
  rw [Fintype.card_coe]
  exact (IsPrimitiveRoot.pow p a (Nat.div_mul_cancel l).symm).card_primitiveRoots

end Facing
end Kummer
end FeedbackProof
end
