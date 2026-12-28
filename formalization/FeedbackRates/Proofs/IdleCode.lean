module

public import FeedbackRates.Proofs.IdleLetters
public import FeedbackRates.Proofs.ProjectionEvent

/-!
# Two additional identities give a binary idempotent and a finite cycle

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

namespace Kit
variable (K : Kit k)

def menu (M : Family k 3) : Family (k+1+2) 3 :=
  Fin.snoc (Fin.cons (α := fun _ => Mat 3) 1 (K.alphabet M)) 1

theorem menu_zero (M : Family k 3) : K.menu M 0 = 1 := by
  change K.menu M (0 : Fin (k+2)).castSucc = _
  rw [menu,Fin.snoc_castSucc,Fin.cons_zero]

theorem menu_last (M : Family k 3) : K.menu M (Fin.last (k+2)) = 1 := by
  rw [menu,Fin.snoc_last]

theorem menu_copy (M : Family k 3) (i : Fin (k+1)) :
    K.menu M i.succ.castSucc = K.alphabet M i := by
  rw [menu,Fin.snoc_castSucc,Fin.cons_succ]

theorem menu_all (M : Family k 3) (i : Fin (k+1+2)) :
    K.menu M i = 1 ∨ K.menu M i = K.projection ∨ ∃ j, K.menu M i = M j := by
  induction i using Fin.lastCases with
  | last => exact Or.inl (K.menu_last M)
  | cast i =>
    induction i using Fin.cases with
    | zero => exact Or.inl (K.menu_zero M)
    | succ i =>
      rw [K.menu_copy,alphabet]
      induction i using Fin.lastCases with
      | last => exact Or.inr (Or.inl (Fin.snoc_last _ _))
      | cast j => exact Or.inr (Or.inr ⟨j,Fin.snoc_castSucc _ _ _⟩)

theorem menu_int (e : ℕ) : integral (K.menu (K.M e)) := by
  intro i
  rcases K.menu_all (K.M e) i with a|a|⟨j,a⟩ <;> rw [a]
  · intro j l; change Zval _; simp [Matrix.one_apply]
  · exact K.proj_int
  exact K.integral_M e _

theorem menu_set (t : ℝ) :
    K.menu (K.varying t) = put (K.menu (K.M 0)) (K.r.succ.castSucc.castSucc,1,2) t := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    ext j l
    simp [K.menu_last,put,Fin.ext_iff];omega
  | cast i =>
    induction i using Fin.cases with
    | zero =>
      ext j l
      simp [menu,put,Fin.ext_iff]
    | succ i =>
      ext j l
      rw [K.menu_copy]
      change (K.alphabet (K.varying t) i) j l =
        if (i.succ.castSucc,j,l) = (K.r.castSucc.succ.castSucc,1,2) then t else
          K.menu (K.M 0) i.succ.castSucc j l
      rw [K.menu_copy]
      induction i using Fin.lastCases with
      | last => simp [alphabet,Fin.ext_iff];omega
      | cast i => simp [alphabet,varying,put,slot]

def bits (e : ℕ) := prefixPair (K.menu (K.M e))

theorem bits_set (e : ℕ) : K.bits e = put (K.bits 0)
    (leafSlot K.r.succ.castSucc 1 2) (integer (Eff.posInt (K.initial e))) := by
  rw [bits,K.set_initial,K.menu_set,Bits.leaf]
  simp [bits]

theorem bits_orbit (e : ℕ) (h : K.represents (fun e _ => halt e)) :
    (halt e ↔ ∃ w : Word 2, w ≠ [] ∧ prod (K.bits e) w = 0) ∧
    (¬ halt e → ∀ w, (prod (K.bits e) w).mulVec (Bits.place 0 K.u) ≠ 0) := by
  have a (n : ¬ halt e) := Bits.survive (K.alive ((K.event h).2 n) (K.menu_all _))
  refine ⟨⟨fun p => ?_,?_⟩,a⟩
  · obtain ⟨v,g⟩ := (K.event h).1 p
    apply Bits.kill (v := v.map (fun i => i.succ.castSucc))
    rw [prod_map,show K.menu (K.M e) ∘ (fun i : Fin (k+1) => i.succ.castSucc) =
      K.alphabet (K.M e) from funext (K.menu_copy _),g]
  rintro ⟨w,_,b⟩
  by_contra n
  apply a n w
  rw [show prod (prefixPair _) w = _ from b,Matrix.zero_mulVec]

end Kit
end Hist
open Hist

theorem prove_idleCode :
  ∃ (k : ℕ) (Q : Family 2 (3 * (k - 1))) (u : Slot 2 (3 * (k - 1))) (v : ℕ → ℕ),
    3 ≤ k ∧ integral Q ∧ u.1 = 0 ∧ Computable v ∧
    ∃ x : Vec (3 * (k - 1)), (∀ j, ∃ n : ℤ, x j = n) ∧
    ∀ e, let B := put Q u (integer (v e))
         B 0 ^ 2 = B 0 ∧ B 1 ^ (k-1) = 1 ∧
         (halt e ↔ ∃ w : Word 2, w ≠ [] ∧ prod B w = 0) ∧
         (¬ halt e → ∀ w, (prod B w).mulVec x ≠ 0) := by
  obtain ⟨k,K,h⟩ := event_kit
  refine ⟨k+1+2,?_⟩
  rw [show k+1+2-1 = k+1+1 by omega,Nat.mul_comm 3]
  exact ⟨K.bits 0,leafSlot K.r.succ.castSucc 1 2,Eff.posInt ∘ K.initial,
    by omega,Bits.integral_pair (K.menu_int _),rfl,Eff.cposInt.comp K.cinit,
    Bits.place 0 K.u,Bits.place_int _ K.iu,fun e => by
      dsimp only [Function.comp_apply]
      rw [← K.bits_set]
      exact ⟨Bits.idempotent (K.menu_zero _),Bits.period (K.menu_last _),K.bits_orbit e h⟩⟩

end FeedbackProof
end
