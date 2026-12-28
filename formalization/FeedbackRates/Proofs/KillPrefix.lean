module

public import FeedbackRates.Proofs.Channels
public import FeedbackRates.Proofs.ReaderUpper

/-!
# Killing a finite collection of events and projecting every remaining block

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

namespace Bundle

open Hist
variable {γ : ℝ} (B : Bundle m h γ) (K : Kit h)

theorem kill {e : ℕ} (rep : K.represents (fun e _ => halt e)) (a : halt e) :
    ∃ v : List B.Instr, play (B.event K e) v = 0 := by
  obtain ⟨w,b⟩ := (K.event rep).1 a
  refine ⟨w.map Sum.inl,?_⟩
  rw [play_map]
  exact b

theorem kill_set (rep : K.represents (fun e _ => halt e)) (z : Axis k → ℕ)
    (s : Finset (Axis k)) :
    ∃ v : List B.Instr, ∀ j ∈ s, halt (z j) → play (B.event K (z j)) v = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w,b⟩ := ih
    by_cases a : halt (z i)
    · obtain ⟨u,d⟩ := B.kill K rep a
      refine ⟨w ++ u,fun j h e => ?_⟩
      rw [play_append]
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [d,Matrix.zero_mul]
      rw [b j h e,Matrix.mul_zero]
    refine ⟨w,fun j h e => ?_⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · contradiction
    exact b j h e

def project : B.Instr := .inl (Fin.last h)
def prepare (w : List B.Instr) := B.project :: (w ++ [B.project])

theorem project_eq (z : Axis k → ℕ) (j : Axis k) :
    B.block K z j B.project = tensor K.projection 1 := by
  simp [block,project,plane,event,Kit.alphabet]

theorem prepared (z : Axis k → ℕ) (j : Axis k) (v : List B.Instr)
    (x : Vec (3*2)) (q : ℝ) :
    ∃ y : Vec 2, q • (play (B.block K z j) (B.prepare v)).mulVec x = simple K.u y ∧
      (play (B.event K (z j)) v = 0 → y = 0) := by
  obtain ⟨y,b⟩ := tensor_projection K x
  rw [prepare,play,play_append,play,play,Matrix.one_mul,B.project_eq,← Matrix.mulVec_mulVec,
    b,← Matrix.mulVec_mulVec,B.on_simple,tensor_act,K.proj_apply,Matrix.one_mulVec]
  let f := (-dotProduct K.v ((play (B.event K (z j)) v).mulVec K.u))
  let u := (play (B.plane j.val) v).mulVec y
  refine ⟨q • f • u,?_,fun e => ?_⟩
  · rw [simple_smul]
    ext i
    simp [simple,f,u]
    ring
  simp [f,e]

variable [NeZero m] {U : Reader m B.State B.Instr}

theorem clear (g : U.Good B.l) (rep : K.represents (fun e _ => halt e))
    (z : Axis k → ℕ) (r : Axis k → ℝ) :
    ∃ w, ∀ x, ∃ y : Axis k → Vec 2,
      (prod (U.lift r (B.block K z)) w).mulVec x = spot U.root (fun j => simple K.u (y j)) ∧
      ∀ j, halt (z j) → y j = 0 := by
  obtain ⟨w,a⟩ := g.reset
  obtain ⟨v,b⟩ := B.kill_set K rep z Finset.univ
  obtain ⟨t,_,c,f⟩ := U.compile g (B.prepare v)
  refine ⟨w ++ t,fun x => ?_⟩
  obtain ⟨u,e⟩ := U.collect r (B.block K z) a x
  choose y d l using fun j => B.prepared K z j v (u j) (r j ^ t.length)
  refine ⟨y,?_,fun j h => l j (b j (Finset.mem_univ _) h)⟩
  rw [prod_act,e,Reader.act,c,f]
  exact congrArg (spot U.root) (funext d)

end Bundle

end Stack
end FeedbackProof
end
