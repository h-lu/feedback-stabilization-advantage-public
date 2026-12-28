module

public import FeedbackRates.Proofs.BinaryRecord
public import FeedbackRates.Proofs.IntegralBlocks

/-!
# Action of the two idle letters on every prefix copy

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Bits
variable {A : Family (k+2) d} {q : Fin (k+1)}

theorem idempotent (h : A 0 = 1) : prefixPair A 0 ^ 2 = prefixPair A 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [sq,← Matrix.mulVec_mulVec]
  obtain ⟨y,e⟩ := to_root A x
  rw [e,zero_place,show (0 : Fin (k+1)).castSucc = 0 from rfl,h,Matrix.one_mulVec]

theorem rotate (h : A (Fin.last (k+1)) = 1) (x : Vec d) (p : Fin (k+1)) :
    (prefixPair A 1).mulVec (place p x) = place (p+1) x := by
  by_cases e : p = Fin.last k
  · subst p
    rw [one_last,h,Matrix.one_mulVec,Fin.last_add_one]
  apply one_next A
  have a : p.val < k := by simp [Fin.ext_iff] at e; omega
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < k+1 by omega),Nat.mod_eq_of_lt (by omega)]

open scoped Fin.CommRing

theorem iterate (h : A (Fin.last (k+1)) = 1) (x : Vec d) (p : Fin (k+1)) (n : ℕ) :
    (prefixPair A 1 ^ n).mulVec (place p x) = place (p + Nat.cast n) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,rotate h,Nat.cast_succ,add_assoc]

theorem place_axis (p : Fin (k+1)) (i : Fin d) :
    place p (axis i) = axis (finProdFinEquiv (p,i)) := by
  ext j
  obtain ⟨⟨q,r⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp [axis,Pi.single_apply,ite_and]

theorem period (h : A (Fin.last (k+1)) = 1) : prefixPair A 1 ^ (k+1) = 1 := by
  ext i j
  obtain ⟨⟨p,r⟩,rfl⟩ := finProdFinEquiv.surjective j
  have a := iterate h (axis r) p (k+1)
  have b := Fin.natCast_self (k+1)
  rw [b,add_zero,place_axis] at a
  simpa [axis,Matrix.mulVec_single_one,Pi.single_apply,Matrix.one_apply] using congrFun a i

theorem place_int (q : Fin (k+1)) {x : Vec d} (b : lattice x) : lattice (place q x) := by
  intro i
  obtain ⟨⟨p,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [place_at]
  exact Zval.ite _ (b _) Zval.zero

theorem kill {v : Word (k+2)} (h : prod A v = 0) :
    ∃ w : Word 2, w ≠ [] ∧ prod (prefixPair A) w = 0 := by
  obtain ⟨w,_,e⟩ := encode A v
  refine ⟨0 :: w,List.cons_ne_nil _ _,Matrix.mulVec_injective ?_⟩
  funext x
  obtain ⟨y,a⟩ := to_root A x
  rw [prod_cons,← Matrix.mulVec_mulVec,a,e,h,Matrix.zero_mulVec,Matrix.zero_mulVec]
  ext; simp [place]

theorem survive {x : Vec d} (h : ∀ w, (prod A w).mulVec x ≠ 0) (w : Word 2) :
    (prod (prefixPair A) w).mulVec (place 0 x) ≠ 0 := by
  obtain ⟨v,p,_,a⟩ := decode A w
  rw [a,← norm_ne_zero_iff,place_norm,norm_ne_zero_iff]
  exact h v

end Bits
end FeedbackProof
end
