module

public import FeedbackRates.Proofs.TapeWindows

/-!
# Counting choices and erasing the finite tape after halting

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

def countMore (w : List (Tile Γ Q)) :=
  w.countP fun i => match i with | .more _ _ => true | _ => false

section
omit [Inhabited Γ] [Inhabited Q]

theorem count_bound (w : List (Tile Γ Q)) : countMore w ≤ w.length := List.countP_le_length

@[simp] theorem count_sep (w : List (Tile Γ Q)) :
    countMore (.sep :: w) = countMore w := by simp [countMore]

@[simp] theorem count_start (w : List (Tile Γ Q)) :
    countMore (.start :: w) = countMore w := by simp [countMore]

@[simp] theorem count_turn (l : List Γ) (s : State Γ Q) (r : List Γ) (w : List (Tile Γ Q)) :
    countMore (turn l s r ++ w) = countMore w := by
  simp [countMore,turn,surround,List.countP_map,Function.comp_def]

@[simp] theorem count_again (l r : List Γ) (w : List (Tile Γ Q)) :
    countMore (again l r ++ w) = countMore w + 1 := by
  simp [countMore,again,surround,List.countP_map,Function.comp_def,add_comm]

end

def uniqueRun (U : Setup Γ Q) (e : ℕ) (c : List (Mark Γ Q)) :=
  ∃ w, U.matchWord e c w ∧ countMore w = 0 ∧ ∀ v, U.matchWord e c v → v = w

theorem before (l : List Γ) (s : State Γ Q) (r : List Γ) (n : s ≠ .loop)
    (h : U.uniqueRun e ((turn l s r).flatMap (U.Y e))) :
    U.uniqueRun e (tapeOf l s r) := by
  obtain ⟨w,g,b,j⟩ := h
  refine ⟨_,(tape_iff l s r).mpr (Or.inl ⟨w,rfl,g⟩),by simp [b],fun v hv => ?_⟩
  obtain ⟨t,rfl,a⟩ := ((tape_iff l s r).mp hv).resolve_right (fun f => n f.1)
  rw [j t a]

theorem clean_left (x : Γ) (l r : List Γ) :
    (turn (x :: l) (.clean : State Γ Q) r).flatMap (U.Y e) = tapeOf l .clean r := by
  rw [turn,writing]
  cases r <;> simp [Y,advance,tapeOf,behind,ahead,sides,List.reverse_append]

theorem clean_right (x : Γ) (r : List Γ) :
    (turn [] (.clean : State Γ Q) (x :: r)).flatMap (U.Y e) = tapeOf [] .clean r := by
  rw [turn,writing]
  simp [Y,advance,tapeOf,behind,ahead,sides]

theorem cleanup (U : Setup Γ Q) (e : ℕ) (l r : List Γ) :
    U.uniqueRun e (tapeOf l .clean r) := by
  induction l with
  | cons x l ih =>
    apply before _ _ _ (by simp)
    rwa [clean_left]
  | nil =>
    induction r with
    | cons y r ih =>
      apply before _ _ _ (by simp)
      rwa [clean_right]
    | nil =>
      apply before _ _ _ (by simp)
      change U.uniqueRun e [stop]
      exact ⟨[],rfl,rfl,fun _ g => done_iff.mp g⟩

end Setup

end Hist
end FeedbackProof
end
