module

public import FeedbackRates.Proofs.KummerTowers

/-!
# Translation labels and exact packet sizes under refinement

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

theorem phase_mod (p : 0 < n) {a b : ℕ} (w : primitive n ^ a = primitive n ^ b) :
    (a : ZMod n) = (b : ZMod n) := by
  have e : IsPrimitiveRoot (primitive n) n := Complex.isPrimitiveRoot_exp _ p.ne'
  have q : ∀ k : ℕ, primitive n ^ (k%n) = primitive n ^ k := fun k => by
    simpa only [← e.eq_orderOf] using pow_mod_orderOf (primitive n) k
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).2
    (e.pow_inj (Nat.mod_lt _ p) (Nat.mod_lt _ p) (by rw [q,q,w]))

theorem uniqueness (p : 0 < n) (d : marked n t r) {g : G} {h k : ι → ℕ}
    (e : sends n r h g) (f : sends n r k g) :
    (fun i => (h i:ZMod n)) = (fun i => (k i:ZMod n)) := by
  ext i
  have u : (r i:ℂ) ≠ 0 := by
    rw [(d i).2]
    exact_mod_cast (Real.exp_pos _).ne'
  exact phase_mod p (mul_right_cancel₀ u ((e.2 i).symm.trans (f.2 i)))

variable {K L : Subgroup G}

def lifts (l : L ≤ K) (x : G ⧸ K) := {y : G ⧸ L | (Subgroup.quotientEquivProdOfLE l y).1 = x}

theorem lift_mem (l : L ≤ K) (x : G ⧸ K) (g : G) :
    (g : G ⧸ L) ∈ lifts l x ↔ (g : G ⧸ K) = x := by
  rfl

theorem lift_index (l : L ≤ K) (x : G ⧸ K) :
    Nat.card (lifts l x) * K.index = L.index := by
  let e := Subgroup.quotientEquivProdOfLE l
  let f : lifts l x ≃ (K ⧸ L.subgroupOf K) := {
    toFun := fun y => (e y.val).2
    invFun := fun a => ⟨e.symm (x,a),by change (e _).1 = x; rw [e.apply_symm_apply]⟩
    left_inv := by
      intro y
      have w : (e y.val).1 = x := y.property
      apply Subtype.ext
      change e.symm (x,(e y.val).2) = y.val
      apply e.injective
      rw [e.apply_symm_apply]
      exact Prod.ext w.symm rfl
    right_inv := by
      intro y
      change (e (e.symm (x,y))).2 = y
      rw [e.apply_symm_apply]
  }
  rw [Nat.card_congr f]
  exact Subgroup.relIndex_mul_index l

variable [Fintype ι]

theorem mass_bound (H : Subgroup G) [H.FiniteIndex] [NeZero n] (d : marked n t r)
    (l : L ≤ lock H n r) (x : G ⧸ lock H n r) :
    L.index ≤ Nat.card (lifts l x) * (H.index*n^(Fintype.card ι+1)) :=
  (lift_index l x).symm.le.trans (Nat.mul_le_mul_left _ (lock_index H d).2)

end Kummer
end FeedbackProof
end
