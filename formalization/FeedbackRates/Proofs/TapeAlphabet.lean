module

public import FeedbackRates.Proofs.FiniteMachine

/-!
# Local transition windows, copy letters, and separators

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

inductive State (Γ Q : Type)
  | loop
  | run (q : Q) (x : Γ)
  | clean
  deriving Fintype

inductive Mark (Γ Q : Type)
  | sep
  | start
  | stop
  | cell (x : Option Γ)
  | head (s : State Γ Q)
  deriving Fintype

inductive Tile (Γ Q : Type)
  | sep
  | start
  | copy (x : Option Γ)
  | step (l : Option Γ) (s : State Γ Q) (r : Option Γ)
  | more (l r : Option Γ)
  deriving Fintype

/-- The contents outside the scanned cell have an end marker at each end. -/
def sides (w : List Γ) : List (Option Γ) := w.map some ++ [none]

def tapeOf (l : List Γ) (s : State Γ Q) (r : List Γ) : List (Mark Γ Q) :=
  (sides l).reverse.map Mark.cell ++ .head s :: (sides r).map Mark.cell

def X : Tile Γ Q → List (Mark Γ Q)
  | .sep => [.sep]
  | .start => [.start]
  | .copy a => [.cell a]
  | .step l s r => [.cell l, .head s, .cell r]
  | .more l r => [.cell l, .head .loop, .cell r]

structure Setup (Γ Q : Type) [Inhabited Q] where
  M : TM0.Machine Γ Q
  z : Γ
  a : Γ
  b : Γ

namespace Setup
variable (U : Setup Γ Q)
open Mark

def beginAt (n e : ℕ) : List (Mark Γ Q) :=
  tapeOf [] .loop (stream U.a U.b n e)

def jump (l r : Option Γ) (x : Γ) : Option (Q × TM0.Stmt Γ) → List (Mark Γ Q)
  | none => [cell l, head .clean, cell r]
  | some (q,.write y) => [cell l, head (.run q y), cell r]
  | some (q,.move .left) =>
    (if l.isSome then [] else [cell none]) ++
      [head (.run q (l.getD default)), cell (some x), cell r]
  | some (q,.move .right) =>
    [cell l, cell (some x), head (.run q (r.getD default))] ++
      (if r.isSome then [] else [cell none])

def advance (l : Option Γ) (s : State Γ Q) (r : Option Γ) : List (Mark Γ Q) :=
  match s with
  | .loop => [cell l, head (.run default U.z), cell r]
  | .run q x => jump l r x (U.M q x)
  | .clean =>
    match l,r with
    | some _,_ => [head .clean,cell r]
    | none,some _ => [cell none,head .clean]
    | none,none => [stop]

def Y (e : ℕ) : Tile Γ Q → List (Mark Γ Q)
  | .sep => [sep]
  | .start => U.beginAt 0 e
  | .copy a => [cell a]
  | .step l s r => U.advance l s r
  | .more l r => [cell l,head .loop,cell (some U.a),cell (some U.b),cell r]

def matchWord (e : ℕ) (c : List (Mark Γ Q)) (w : List (Tile Γ Q)) : Prop :=
  w.flatMap X ++ [sep,stop] = sep :: (c ++ w.flatMap (U.Y e))

omit [Inhabited Γ] [Inhabited Q] in
theorem tapeOf_fresh (l : List Γ) (s : State Γ Q) (r : List Γ) :
    sep ∉ tapeOf l s r ∧ start ∉ tapeOf l s r ∧ tapeOf l s r ≠ [stop] := by
  cases l <;> simp [tapeOf,sides,List.reverse_append]

omit [Inhabited Γ] [Inhabited Q] in
theorem top_data (i : Tile Γ Q) :
    X i ≠ [] ∧ (sep ∈ X i ↔ i = .sep) ∧ (start ∈ X i ↔ i = .start) ∧ stop ∉ X i := by
  cases i <;> simp [X]

theorem next_data (l : Option Γ) (s : State Γ Q) (r : Option Γ) :
    U.advance l s r ≠ [] ∧ sep ∉ U.advance l s r ∧ start ∉ U.advance l s r := by
  cases s with
  | loop => simp [advance]
  | clean => cases l <;> cases r <;> simp [advance]
  | run q x =>
    unfold advance jump
    split <;> simp <;> split <;> simp

theorem bottom_data (e : ℕ) (i : Tile Γ Q) :
    U.Y e i ≠ [] ∧ (sep ∈ U.Y e i ↔ i = .sep) ∧ start ∉ U.Y e i := by
  cases i with
  | step l s r => simpa [Y] using U.next_data l s r
  | start => simp [Y,beginAt,tapeOf,sides]
  | _ => simp [Y]

theorem distinct (e : ℕ) :
    Function.Injective (fun i : Tile Γ Q => (X i,U.Y e i)) := by
  intro i j
  cases i <;> cases j <;> simp [X,Y,advance] <;> grind

end Setup

end Hist
end FeedbackProof
end
