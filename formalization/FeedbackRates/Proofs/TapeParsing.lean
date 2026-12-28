module

public import FeedbackRates.Proofs.TapeAlphabet

/-!
# Separator cancellation and the forced initial block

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

theorem cancel_at {α : Type} {s : α} {a b u v : List α} (ha : s ∉ a) (hb : s ∉ b)
    (p : a ++ s :: u = b ++ s :: v) : a = b ∧ u = v := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using p
    | cons x b => simp at p; exact (hb (by simp [p.1])).elim
  | cons x a ih =>
    cases b with
    | nil => simp at p; exact (ha (by simp [p.1])).elim
    | cons y b =>
      simp at p ha hb
      obtain ⟨rfl,h⟩ := p
      obtain ⟨rfl,rfl⟩ := ih ha.2 hb.2 h
      exact ⟨rfl,rfl⟩

omit [Inhabited Γ] [Inhabited Q] in
theorem split_at_sep (w : List (Tile Γ Q)) :
    ∃ v t u, w = v ++ t ∧ sep ∉ v.flatMap X ∧ t.flatMap X ++ [sep,stop] = sep :: u := by
  induction w with
  | nil => exact ⟨[],[],[stop],rfl,by simp,rfl⟩
  | cons i w ih =>
    by_cases h : i = .sep
    · subst i; exact ⟨[],Tile.sep :: w,_,rfl,by simp,rfl⟩
    obtain ⟨v,t,u,rfl,b,a⟩ := ih
    exact ⟨i :: v,t,u,rfl,by simp [b,(top_data i).2.1,h],a⟩

theorem decompose (hc : sep ∉ c) (hn : c ≠ [stop]) :
    U.matchWord e c w ↔ ∃ v t, w = Tile.sep :: (v ++ t) ∧ v.flatMap X = c ∧
      U.matchWord e (v.flatMap (U.Y e)) t := by
  constructor
  · intro h
    cases w with
    | nil => exact (hn (by simpa [matchWord] using h.symm)).elim
    | cons i w =>
      have b : i = .sep := by
        cases i <;> simp [matchWord,X] at h ⊢
      subst i
      obtain ⟨v,t,u,rfl,b,a⟩ := split_at_sep w
      have p : v.flatMap X ++ sep :: u =
          c ++ sep :: (v.flatMap (U.Y e) ++ t.flatMap (U.Y e)) := by
        simpa [matchWord,X,Y,a] using h
      obtain ⟨g,rfl⟩ := cancel_at b hc p
      exact ⟨v,t,rfl,g,a⟩
  rintro ⟨v,t,rfl,rfl,h⟩
  unfold matchWord at *
  simp [X,Y,h]

omit [Inhabited Γ] [Inhabited Q] in
theorem no_stop (w : List (Tile Γ Q)) : stop ∉ w.flatMap X := by
  simp only [List.mem_flatMap]
  exact fun ⟨i,_,h⟩ => (top_data i).2.2.2 h

theorem done_iff : U.matchWord e [stop] w ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons i v =>
      have b : i = .sep := by cases i <;> simp [matchWord,X] at h ⊢
      subst i
      have eq : v.flatMap X ++ [sep,stop] = stop :: sep :: v.flatMap (U.Y e) := by
        simpa [matchWord,X,Y] using h
      have a := no_stop v
      cases g : v.flatMap X with
      | nil => simp [g] at eq
      | cons x w => simp [g] at eq a; exact (a.1 eq.1.symm).elim
  rintro rfl
  rfl

theorem no_start (hc : start ∉ c) (h : U.matchWord e c w) : Tile.start ∉ w := by
  intro a
  have b : start ∈ w.flatMap X ++ [sep,stop] :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,a,by simp [X]⟩)
  rw [h] at b
  simp [hc] at b
  obtain ⟨i,_,hi⟩ := b
  exact (U.bottom_data e i).2.2 hi

omit [Inhabited Γ] [Inhabited Q] in
theorem top_nil (h : w.flatMap X = []) : w = [] := by
  cases w with
  | nil => rfl
  | cons i w => simp [(top_data i).1] at h

omit [Inhabited Γ] [Inhabited Q] in
theorem top_start (h : w.flatMap X = [start]) : w = [.start] := by
  cases w with
  | nil => simp at h
  | cons i w =>
    cases i <;> simp [X] at h
    have a : w = [] := top_nil (by simpa [X] using h)
    rw [a]

theorem first_iff :
    U.matchWord e [start] w ↔ ∃ t, w = Tile.sep :: Tile.start :: t ∧
      U.matchWord e (U.beginAt 0 e) t := by
  rw [decompose (by simp) (by simp)]
  constructor
  · rintro ⟨v,t,rfl,b,a⟩
    rw [top_start b] at a ⊢
    exact ⟨t,rfl,by simpa [Y] using a⟩
  rintro ⟨t,rfl,a⟩
  exact ⟨[.start],t,rfl,rfl,by simpa [Y]⟩

end Setup

end Hist
end FeedbackProof
end
