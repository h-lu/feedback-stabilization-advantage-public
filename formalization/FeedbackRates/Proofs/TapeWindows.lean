module

public import FeedbackRates.Proofs.TapeParsing

/-!
# The three cells around a state force a unique transition tile

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist
open Turing

variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]

namespace Setup
open Mark
variable {U : Setup Γ Q} {e : ℕ} {w : List (Tile Γ Q)} {c : List (Mark Γ Q)}

theorem flat_single {α β : Type} (f : α → β) (w : List α) :
    w.flatMap (fun a => [f a]) = w.map f := by
  induction w <;> simp [*]

section
omit [Inhabited Γ] [Inhabited Q]

theorem no_head (w : List (Tile Γ Q)) (s : State Γ Q) (u : List (Mark Γ Q)) :
    w.flatMap X ≠ head s :: u := by
  cases w with
  | nil => simp
  | cons i w => cases i <;> simp [X]

theorem passive (v : List (Option Γ)) (h : w.flatMap X = v.map cell) :
    w = v.map Tile.copy := by
  induction v generalizing w with
  | nil => exact top_nil h
  | cons x v ih =>
    cases w with
    | nil => simp at h
    | cons i w =>
      cases i with
      | copy a =>
        simp [X] at h
        simp [h.1,ih h.2]
      | _ => cases v <;> simp [X] at h

theorem window (l r : Option Γ) (s : State Γ Q) (u v : List (Option Γ))
    (h : w.flatMap X = u.map cell ++ cell l :: head s :: cell r :: v.map cell) :
    w = u.map Tile.copy ++ .step l s r :: v.map Tile.copy ∨
    (s = .loop ∧ w = u.map Tile.copy ++ .more l r :: v.map Tile.copy) := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => simp at h
    | cons i w =>
      cases i with
      | copy a =>
        simp [X] at h
        exact (no_head _ _ _ h.2).elim
      | step p a q =>
        simp [X] at h
        rcases h with ⟨rfl,rfl,rfl,g⟩
        exact Or.inl (by simp [passive v g])
      | more p q =>
        simp [X] at h
        rcases h with ⟨rfl,rfl,rfl,g⟩
        exact Or.inr ⟨rfl,by simp [passive v g]⟩
      | _ => simp [X] at h
  | cons x u ih =>
    cases w with
    | nil => simp at h
    | cons i w =>
      cases i with
      | copy a =>
        simp [X] at h
        obtain ⟨rfl,g⟩ := h
        simpa using ih g
      | _ => cases u <;> simp [X] at h

def behind (l : List Γ) := (sides l).tail.reverse
def ahead (r : List Γ) := (sides r).tail

theorem sides_eq (r : List Γ) : sides r = r.head? :: ahead r := by
  cases r <;> rfl

theorem center (l : List Γ) (s : State Γ Q) (r : List Γ) :
    tapeOf l s r = (behind l).map cell ++
      cell l.head? :: head s :: cell r.head? :: (ahead r).map cell := by
  unfold tapeOf
  rw [sides_eq l,sides_eq r]
  simp [behind,ahead]

def surround (l r : List Γ) (i : Tile Γ Q) :=
  (behind l).map Tile.copy ++ i :: (ahead r).map Tile.copy

def turn (l : List Γ) (s : State Γ Q) (r : List Γ) :=
  surround l r (.step l.head? s r.head?)

def again (l r : List Γ) : List (Tile Γ Q) :=
  surround l r (.more l.head? r.head?)

theorem reading (l : List Γ) (s : State Γ Q) (r : List Γ) :
    w.flatMap X = tapeOf l s r ↔ w = turn l s r ∨ s = .loop ∧ w = again l r := by
  rw [center]
  refine ⟨window _ _ _ _ _,?_⟩
  rintro (rfl|⟨rfl,rfl⟩) <;> simp [turn,again,surround,List.flatMap_map,flat_single,X]

end

theorem tape_iff (l : List Γ) (s : State Γ Q) (r : List Γ) :
    U.matchWord e (tapeOf l s r) w ↔
      (∃ t, w = .sep :: (turn l s r ++ t) ∧ U.matchWord e ((turn l s r).flatMap (U.Y e)) t) ∨
      (s = .loop ∧ ∃ t, w = .sep :: (again l r ++ t) ∧
        U.matchWord e ((again l r).flatMap (U.Y e)) t) := by
  rw [decompose (tapeOf_fresh l s r).1 (tapeOf_fresh l s r).2.2]
  simp only [reading]
  constructor
  · rintro ⟨v,t,rfl,b,h⟩
    rcases b with rfl | ⟨rfl,rfl⟩
    · exact Or.inl ⟨t,rfl,h⟩
    exact Or.inr ⟨rfl,t,rfl,h⟩
  rintro (⟨t,rfl,a⟩ | ⟨rfl,t,rfl,a⟩)
  · exact ⟨_,t,rfl,Or.inl rfl,a⟩
  exact ⟨_,t,rfl,Or.inr ⟨rfl,rfl⟩,a⟩

theorem writing (l r : List Γ) (i : Tile Γ Q) :
    (surround l r i).flatMap (U.Y e) =
      (behind l).map cell ++ U.Y e i ++ (ahead r).map cell := by
  simp [surround,List.flatMap_map,flat_single,Y]

end Setup

end Hist
end FeedbackProof
end
