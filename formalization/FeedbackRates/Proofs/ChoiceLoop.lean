module

public import FeedbackRates.Proofs.TapeStep

/-!
# Bijection between accepted lengths and matching tile lists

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

variable (U) in
def running (n e : ℕ) : Frame Γ Q := ⟨[],default,U.z,stream U.a U.b n e⟩

variable (U) in
def exits (n e : ℕ) : List (Tile Γ Q) :=
  .sep :: turn [] .loop (stream U.a U.b n e)

variable (U) in
def repeats (n e : ℕ) : List (Tile Γ Q) :=
  .sep :: again [] (stream U.a U.b n e)

omit [Inhabited Γ] in
@[simp] theorem count_exits (n e : ℕ) (w : List (Tile Γ Q)) :
    countMore (U.exits n e ++ w) = countMore w := by simp [exits]

omit [Inhabited Γ] in
@[simp] theorem count_repeats (n e : ℕ) (w : List (Tile Γ Q)) :
    countMore (U.repeats n e ++ w) = countMore w + 1 := by simp [repeats]

theorem loop_iff (n : ℕ) :
    U.matchWord e (U.beginAt n e) w ↔
      (∃ t, w = U.exits n e ++ t ∧ U.matchWord e (U.running n e).view t) ∨
      (∃ t, w = U.repeats n e ++ t ∧ U.matchWord e (U.beginAt (n+1) e) t) := by
  let r := stream U.a U.b n e
  have a : (turn [] (.loop : State Γ Q) r).flatMap (U.Y e) = (U.running n e).view := by
    rw [turn,writing,Frame.view,center]
    simp [Y,advance,running,r]
  have b : (again [] r).flatMap (U.Y e) = U.beginAt (n+1) e := by
    change _ = tapeOf [] .loop (U.a :: U.b :: r)
    rw [again,writing]
    cases h : r <;> simp [Y,tapeOf,ahead,behind,sides]
  change U.matchWord e (tapeOf [] .loop r) w ↔ _
  simp only [tape_iff,a,b,eq_self,true_and]
  rfl

variable (U) in
def terminates (n e : ℕ) : Prop := (TM0.eval U.M (U.z :: stream U.a U.b n e)).Dom

theorem start_success {n} (h : U.matchWord e (U.running n e).view w) :
    U.terminates n e ∧ countMore w = 0 := by
  have a := (U.running n e).sound h
  obtain ⟨v,_,b,j⟩ := (U.running n e).complete (e := e) a
  exact ⟨a,(j _ h).symm ▸ b⟩

theorem start_unique {n} (h : U.terminates n e) :
    U.uniqueRun e (U.running n e).view :=
  (U.running n e).complete h

theorem admits {n} (h : U.matchWord e (U.beginAt n e) w) :
    U.terminates (n + countMore w) e := by
  induction hm : countMore w generalizing n w with
  | zero =>
    rcases (loop_iff n).mp h with ⟨t,rfl,p⟩|⟨t,rfl,p⟩
    · simpa using (start_success p).1
    simp at hm
  | succ j ih =>
    rcases (loop_iff n).mp h with ⟨t,rfl,p⟩|⟨t,rfl,p⟩
    · simp [(start_success p).2] at hm
    simp at hm
    rw [show n+j.succ = n+1+j by omega]
    exact ih p hm

theorem unique_path (n j : ℕ) (h : U.terminates (n+j) e) :
    ∃! w, U.matchWord e (U.beginAt n e) w ∧ countMore w = j := by
  induction j generalizing n with
  | zero =>
    obtain ⟨v,p,b,u⟩ := start_unique h
    refine ⟨_,⟨(loop_iff _).mpr (Or.inl ⟨v,rfl,p⟩),by simp [b]⟩,?_⟩
    rintro w ⟨hw,cw⟩
    rcases (loop_iff n).mp hw with ⟨t,rfl,g⟩|⟨t,rfl,g⟩
    · rw [u t g]
    simp at cw
  | succ j ih =>
    rw [show n+j.succ = n+1+j by omega] at h
    obtain ⟨v,⟨p,b⟩,u⟩ := ih (n+1) h
    refine ⟨_,⟨(loop_iff _).mpr (Or.inr ⟨v,rfl,p⟩),by simp [b]⟩,?_⟩
    rintro w ⟨hw,cw⟩
    rcases (loop_iff n).mp hw with ⟨t,rfl,g⟩|⟨t,rfl,g⟩
    · simp [(start_success g).2] at cw
    rw [u t ⟨g,by simpa using cw⟩]

theorem bijection (U : Setup Γ Q) (e : ℕ) :
    BijOn countMore {w | U.matchWord e [start] w} {n | U.terminates n e} := by
  have b : MapsTo countMore {w | U.matchWord e [start] w} {n | U.terminates n e} := by
    intro w hw
    obtain ⟨t,rfl,g⟩ := first_iff.mp hw
    simpa using admits g
  refine ⟨b,fun w hw v hv h => ?_,fun n hn => ?_⟩
  · obtain ⟨u,rfl,p⟩ := first_iff.mp hw
    obtain ⟨t,rfl,g⟩ := first_iff.mp hv
    simp at h
    obtain ⟨l,_,a⟩ := unique_path _ _ (admits p)
    rw [a u ⟨p,rfl⟩,a t ⟨g,h.symm⟩]
  obtain ⟨w,⟨h,c⟩,_⟩ := unique_path (U := U) (e := e) 0 n (by simpa using hn)
  exact ⟨_,first_iff.mpr ⟨w,rfl,h⟩,by simpa using c⟩

end Setup

end Hist
end FeedbackProof
end
