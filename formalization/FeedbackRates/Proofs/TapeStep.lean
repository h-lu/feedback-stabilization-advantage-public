module

public import FeedbackRates.Proofs.TapeCleanup

/-!
# Agreement of local rewrites with Post machine transitions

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

structure Frame (Γ Q : Type) where
  l : List Γ
  q : Q
  x : Γ
  r : List Γ

namespace Frame
variable (A : Frame Γ Q)

def view : List (Mark Γ Q) := tapeOf A.l (.run A.q A.x) A.r
def block : List (Tile Γ Q) := turn A.l (.run A.q A.x) A.r
def real : TM0.Cfg Γ Q := ⟨A.q,⟨A.x,ListBlank.mk A.l,ListBlank.mk A.r⟩⟩

def changeTo (q : Q) : TM0.Stmt Γ → Frame Γ Q
  | .write x => ⟨A.l,q,x,A.r⟩
  | .move .left => ⟨A.l.tail,q,A.l.headI,A.x :: A.r⟩
  | .move .right => ⟨A.x :: A.l,q,A.r.headI,A.r.tail⟩

theorem halted (h : U.M A.q A.x = none) :
    TM0.step U.M A.real = none ∧ A.block.flatMap (U.Y e) = tapeOf A.l .clean A.r := by
  constructor
  · simp [TM0.step,real,h]
  rw [block,turn,writing,center]
  simp [Y,advance,h,jump]

theorem executed {q : Q} {j : TM0.Stmt Γ} (h : U.M A.q A.x = some (q,j)) :
    TM0.step U.M A.real = some (A.changeTo q j).real ∧
    A.block.flatMap (U.Y e) = (A.changeTo q j).view := by
  constructor
  · simp only [TM0.step,real,h,Option.map_some]
    cases j with
    | write => rfl
    | move d => cases d <;> rfl
  rw [block,turn,writing]
  simp only [Y,advance,h]
  cases j with
  | write x => rw [view,center]; simp [changeTo,jump]
  | move d =>
    obtain ⟨l,p,x,r⟩ := A
    cases d <;> cases l <;> cases r <;>
      simp [changeTo,view,jump,tapeOf,sides,ahead,behind,List.reverse_append]

theorem recurrence :
    U.matchWord e A.view w ↔ ∃ t, w = .sep :: (A.block ++ t) ∧
      U.matchWord e (A.block.flatMap (U.Y e)) t := by
  simpa [view,block] using (tape_iff (U := U) (e := e) (w := w) A.l (.run A.q A.x) A.r)

theorem sound (h : U.matchWord e A.view w) :
    (StateTransition.eval (TM0.step U.M) A.real).Dom := by
  induction hn : w.length using Nat.strong_induction_on generalizing A w with
  | _ n ih =>
    obtain ⟨t,rfl,b⟩ := A.recurrence.mp h
    rcases a : U.M A.q A.x with _ | ⟨q,j⟩
    · exact Part.dom_iff_mem.mpr ⟨_,StateTransition.mem_eval.mpr
        ⟨.refl,(A.halted (e := e) a).1⟩⟩
    obtain ⟨p,g⟩ := A.executed (e := e) a
    rw [g] at b
    rw [StateTransition.reaches_eval (Relation.ReflTransGen.single p)]
    exact ih t.length (by simp at hn; omega) _ b rfl

theorem complete (h : (StateTransition.eval (TM0.step U.M) A.real).Dom) :
    U.uniqueRun e A.view := by
  obtain ⟨c,b⟩ := Part.dom_iff_mem.mp h
  refine StateTransition.evalInduction
    (C := fun a => ∀ B : Frame Γ Q, B.real = a → U.uniqueRun e B.view)
    b ?_ A rfl
  rintro _ _ ih B rfl
  apply before _ _ _ (by simp)
  change U.uniqueRun e (B.block.flatMap (U.Y e))
  rcases a : U.M B.q B.x with _ | ⟨q,j⟩
  · rw [(B.halted a).2]
    exact U.cleanup _ _ _
  obtain ⟨p,g⟩ := B.executed (e := e) a
  rw [g]
  exact ih _ p _ rfl

end Frame

end Setup

end Hist
end FeedbackProof
end
