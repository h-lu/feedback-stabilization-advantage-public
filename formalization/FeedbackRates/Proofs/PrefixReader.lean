module

public import FeedbackRates.Proofs.Model
public import Mathlib.Data.Set.Finite.List

/-!
# A synchronizing variable-length reader with an idle letter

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

/-- Each transition moves the state and emits a finite instruction string. -/
structure Reader (m : ℕ) (S I : Type) where
  root : S
  step : S → Fin m → S
  out : S → Fin m → List I

namespace Reader

variable (U : Reader m S I)

def dest (x : S) : Word m → S
  | [] => x
  | i :: w => dest (U.step x i) w

def run (x : S) : Word m → List I
  | [] => []
  | i :: w => U.out x i ++ run (U.step x i) w

theorem dest_append (x : S) (v w : Word m) :
    U.dest x (v ++ w) = U.dest (U.dest x v) w := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih => exact ih _

theorem run_append (x : S) (v w : Word m) :
    U.run x (v ++ w) = U.run x v ++ U.run (U.dest x v) w := by
  induction v generalizing x with
  | nil => simp [dest,run]
  | cons i v ih => simp [dest,run,ih]

structure Good [NeZero m] (l : ℕ) : Prop where
  reset : ∃ w, ∀ s, U.dest s w = U.root
  idle : U.step U.root 0 = U.root
  quiet : ∀ i, U.out U.root i = []
  injective : Function.Injective (U.step U.root)
  last : ∀ s i, i ≠ 0 → U.out s i = []
  realize : ∀ i, ∃ w : Word m, w.length = l ∧ U.dest U.root w = U.root ∧ U.run U.root w = [i]

theorem compile [NeZero m] (a : U.Good l) (v : List I) :
    ∃ w, w.length = v.length*l ∧ U.dest U.root w = U.root ∧ U.run U.root w = v := by
  induction v with
  | nil => exact ⟨[],by simp,rfl,rfl⟩
  | cons i v ih =>
    obtain ⟨w,e,x,y⟩ := ih
    obtain ⟨u,g,b,c⟩ := a.realize i
    exact ⟨u ++ w,by simp [g,e,Nat.succ_mul,add_comm],
      by rw [dest_append,b,x],by rw [run_append,b,c,y];rfl⟩

theorem idle_word [NeZero m] (a : U.Good l) (n : ℕ) :
    U.dest U.root (List.replicate n 0) = U.root ∧ U.run U.root (List.replicate n 0) = [] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simpa [List.replicate_succ,dest,run,a.idle,a.quiet] using ih

end Reader

abbrev Prefix (m n : ℕ) := {v : Word m // v.length < n+2}

instance : Fintype (Prefix m n) := (List.finite_length_lt (Fin m) (n+2)).fintype

namespace Prefix

def start (m n : ℕ) : Prefix m n := ⟨[],by simp⟩

variable [NeZero m]

def next (v : Prefix m n) (i : Fin m) : Prefix m n :=
  if v.val = [] ∧ i = 0 then start _ _
  else if h : v.val.length+1 < n+2 then ⟨v.val ++ [i],by simpa using h⟩ else start _ _

def reader (f : Word m → List I) (n : ℕ) : Reader m (Prefix m n) I where
  root := start _ _
  step := next
  out v i := if v.val.length+1 = n+2 ∧ i = 0 then f v.val else []

theorem step_root (i : Fin m) :
    (next (start m n) i).val = if i = 0 then [] else [i] := by
  by_cases e : i = 0 <;> simp [next,start,e]

theorem next_inj : Function.Injective (next (start m n)) := by
  intro i j e
  have a := congrArg Subtype.val e
  rw [step_root,step_root] at a
  split_ifs at a <;> simp_all

theorem reset (f : Word m → List I) {s : ℕ} (v : Prefix m n)
    (h : n+2 ≤ v.val.length+s) : (reader f n).dest v (List.replicate s 0) = start m n := by
  have z : ∀ t, (reader f n).dest (start m n) (List.replicate t 0) = start m n := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ,Reader.dest,show (reader f n).step (start m n) 0 =
        start m n from Subtype.ext (by simp [reader,next,start])]
      exact ih
  induction s generalizing v with
  | zero => exact False.elim (v.property.not_ge (by simpa using h))
  | succ s ih =>
    rw [List.replicate_succ,Reader.dest]
    change (reader f n).dest (next v 0) _ = _
    unfold next
    split_ifs
    · exact z _
    · apply ih
      simp only [List.length_append,List.length_singleton]
      omega
    exact z _

end Prefix

end Stack
end FeedbackProof
end
