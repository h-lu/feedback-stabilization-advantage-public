module

public import FeedbackRates.Proofs.TwoDrops
public import FeedbackRates.Proofs.FixedOpen

/-!
# The three two-value classifications with a prescribed or free dimension

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

open Eff

variable {D P Q : Input → Prop} {c : ℚ}

theorem exclusive {z : Input} (v : valid z) : ¬ equal z ↔ strict z := by
  have : NeZero z.1 := ⟨v.1.ne'⟩
  have : NeZero z.2.1 := ⟨v.2.1.ne'⟩
  exact ⟨(F_le_L _).lt_of_ne,LT.lt.ne⟩

theorem duality (h : complete REPred REPred D P) (v : ∀ z, D z → (¬P z ↔ Q z)) :
    complete coCE coCE D Q := by
  obtain ⟨⟨S,p,b⟩,a⟩ := h
  constructor
  · exact ⟨fun x => ¬ S x,p.of_eq (fun _ => not_not.symm),
      fun z e => (not_congr (b z e)).trans (v z e)⟩
  intro G t
  obtain ⟨f,c,e⟩ := a _ t
  exact ⟨f,c,fun x => ⟨(e x).1,not_not.symm.trans
    ((not_congr (e x).2).trans (v _ (e x).1))⟩⟩

theorem no_other_side {R : Input → Prop} (t : hard REPred (fun z => D z ∧ Q z) P)
    (a : ∀ z, D z → (¬P z ↔ R z)) : ¬ onDomain REPred D R := by
  obtain ⟨f,c,e⟩ := t halt re_halt
  rintro ⟨S,p,b⟩
  exact no_complement ((re_pull p c).of_eq (fun x =>
    ((b _ (e x).1.1).trans (a _ (e x).1.1).symm).trans (not_congr (e x).2.symm)))

theorem both_classes (hm : 2 ≤ m) (a : admissible m c)
    (b : ∀ z, D z → twoValues m c z) (h : Sim D c (1/c) 1) : twoClasses D c := by
  obtain ⟨pc,g,_,u⟩ := constants hm a
  have t := first_drop pc a.2 h
  have e := second_drop pc a.2 h
  have v (z) (d : D z) := exclusive (b z d).1
  have p : (c:ℝ) < 1 := by exact_mod_cast a.2
  have j : complete REPred REPred (fun z => D z ∧ F (read z) = c) equal := by
    have l : REPred (fun z => valid z ∧ L (read z) < 1) := by
      simpa only [id_eq,Rat.cast_one,radius,Bool.false_eq_true,ite_false] using
        LinearTest.re_cut false (Computable.id (α := Input)) (Computable.const 1)
    refine ⟨⟨_,l,fun z d => ?_⟩,e⟩
    obtain ⟨w,_,_,q⟩ := b z d.1
    rw [equal,d.2]
    exact ⟨fun y => (q.resolve_right y.2.ne).symm,fun y => ⟨w,y ▸ p⟩⟩
  have j' : complete REPred REPred (fun z => D z ∧ L (read z) = 1) strict :=
    ⟨⟨_,Direct.semi_one,fun z d => by simp [strict,d.2,(b z d.1).1]⟩,t⟩
  have q := Stack.upper hm pc a.2.le g u
  exact ⟨completeness (by decide) (transport q
      (fun z d => two_separated pc a.2 (b z d)) (fun _ _ => Iff.rfl)) (h.hardness pc g),
    no_other_side e v,no_other_side t (fun z d => (not_congr (v z d).symm).trans not_not),
    j',j,duality j (fun z d => v z d.1)⟩

end Stack

open Stack

theorem prove_twoRatePromises :
  ∀ m : ℕ, 2 ≤ m → ∀ c : ℚ, admissible m c →
    twoClasses (twoValues m c) c ∧
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, twoClasses (fun z => twoValues m c z ∧ z.2.1 = d) c := by
  intro m hm c a
  obtain ⟨pc,g,l,u⟩ := constants hm a
  obtain ⟨_,_,w⟩ := simulations hm g l
  obtain ⟨D,p,_,b⟩ := w pc 1 le_rfl u
  have e (d : ℕ) (h : D ≤ d) : Sim (fun z => twoValues m c z ∧ z.2.1 = d) c (1/c) 1 := by
    obtain ⟨_,_,_,s⟩ := b _ h
    exact s.weaken fun _ => on_grid pc
  exact ⟨both_classes hm a (fun _ => id) ((e D le_rfl).weaken (fun _ h => h.1)),
    D,p,fun d h => both_classes hm a (fun _ r => r.1) (e d h)⟩

end FeedbackProof
end
