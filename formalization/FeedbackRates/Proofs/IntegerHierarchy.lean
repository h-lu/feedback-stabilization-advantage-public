module

public import FeedbackRates.Proofs.TaggedModes

/-!
# Fixed dimensions, fixed numbers of modes, and the full one-slot hierarchy

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hierarchy
open Eff Computable LinearTest
variable {X : Type} [Primcodable X] {D P S : X → Prop}

def widen (J : Slice 2 d) (a : J.u.1 = 0) (k p : ℕ) : Slice (2+k) (d+(p+1)) where
  A := tagged J.A k p
  u := upSlot J.u k p
  amount := J.amount
  comp := J.comp
  entries := tagged_int J.entries k p
  uniform t := by
    let : NeZero d := ⟨J.pos_d.ne'⟩
    rw [← tagged_put J.A J.u a]
    exact ⟨tagged_inj (J.uniform t).1 _ _,(tagged_rates _ _ _).1.trans (J.uniform t).2⟩

theorem widened {J : Slice 2 d} (h : exactTotal J) (a : J.u.1 = 0) (k p : ℕ) :
    exactTotal (widen J a k p) := by
  let : NeZero d := ⟨J.pos_d.ne'⟩
  intro e
  have b : (widen J a k p).B e = tagged (J.B e) k p :=
    (tagged_put J.A J.u a _ _ _).symm
  rw [b,(tagged_rates _ _ _).2,h e]

end Hierarchy

open Hierarchy

theorem prove_integerHierarchy :
  (∃ m : ℕ, 3 ≤ m ∧ oneSlotHierarchy m 5) ∧
  (∃ d : ℕ, 0 < d ∧ oneSlotHierarchy 2 d) ∧
  (∀ m : ℕ, 2 ≤ m → ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D,
    oneSlotHierarchy m d ∧ classifications (shape m d) ∧
    classifications (fun z => shape m d z ∧ F (read z) = 1)) := by
  obtain ⟨k,K,h⟩ := Hist.prefix_kit
  obtain ⟨a,b⟩ := generators h
  refine ⟨⟨k+1+3,by omega,on_integer a⟩,
    ⟨(k+2+1)*5,K.binary.pos_d,on_integer b⟩,fun m hm =>
    ⟨(k+2+1)*5+1,by omega,?_⟩⟩
  intro d hd
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_assoc _ 1 v,Nat.add_comm 1 v]
  exact actual_size (widened b rfl u v)

end FeedbackProof
end
