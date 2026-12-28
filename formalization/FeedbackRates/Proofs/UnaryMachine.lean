module

public import FeedbackRates.Proofs.RealFinite
public import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# A fixed deterministic interpreter for every finite halting prefix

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

open Eff Computable ToPartrec

def accepts (e n : ℕ) := ∀ l < n, (run e l).Dom

theorem re_accepts : REPred (fun x : ℕ × ℕ => accepts x.2 x.1) := by
  obtain ⟨s,h,v⟩ := semi_all_lt (X := ℕ × ℕ) (D := fun _ => True)
    (n := Prod.fst) (r := fun x l => (run x.2 l).Dom) fst
    (semi_of_re (run_part.comp (snd.comp fst) snd).dom_re)
  exact h.of_eq fun x => v x trivial

theorem checker (P : ℕ → ℕ → Prop) (re : REPred (fun x : ℕ × ℕ => P x.2 x.1)) : ∃ c : Code, ∀ e n : ℕ, (c.eval [n+1,e+1]).Dom ↔ P e n := by
  obtain ⟨f,h,u⟩ := re_function re
  have a : Partrec₂ (fun n e => f (n-1,e-1)) :=
    h.comp ((natSub fst (const 1)).pair (natSub snd (const 1)))
  obtain ⟨c,b⟩ := Code.exists_code (Nat.Partrec'.part_iff₂.mpr a)
  refine ⟨c,fun e n => ?_⟩
  have eq := b ⟨[n+1,e+1],rfl⟩
  change c.eval [n+1,e+1] = _ at eq
  rw [eq]
  exact (u (n,e)).symm

/-- Count an initial block of ones, consuming its zero delimiter.
The accumulator is incremented also on exit, so both answers have an offset one. -/
def countFirst : Code :=
  .fix (.cons .tail (.cons .succ (.comp .tail .tail)))

def countSecond : Code :=
  .fix (.cons (.comp .tail .tail)
    (.cons .succ (.cons .tail (.comp .tail (.comp .tail .tail)))))

def unary (n : ℕ) := List.replicate n (1 : ℕ)

set_option backward.isDefEq.respectTransparency false

theorem first_eval (n x : ℕ) (w : List ℕ) :
    countFirst.eval (x :: (unary n ++ 0 :: w)) = Part.some ((x+n+1) :: w) := by
  rw [countFirst,Code.fix_eval,Part.eq_some_iff]
  induction n generalizing x with
  | zero => exact PFun.fix_stop (by simp [unary])
  | succ n ih =>
    rw [show unary (n+1) = 1 :: unary n from List.replicate_succ]
    apply PFun.mem_fix_iff.mpr
    refine Or.inr ⟨(x+1) :: (unary n ++ 0 :: w),?_,?_⟩
    · simp
    simpa only [show x+n.succ+1=x+1+n+1 by omega] using ih (x+1)

theorem second_eval (n x e : ℕ) (w : List ℕ) :
    countSecond.eval (x :: e :: (unary n ++ 0 :: w)) = Part.some ((x+n+1) :: e :: w) := by
  rw [countSecond,Code.fix_eval,Part.eq_some_iff]
  induction n generalizing x with
  | zero => exact PFun.fix_stop (by simp [unary])
  | succ n ih =>
    rw [show unary (n+1) = 1 :: unary n from List.replicate_succ]
    apply PFun.mem_fix_iff.mpr
    refine Or.inr ⟨(x+1) :: e :: (unary n ++ 0 :: w),?_,?_⟩
    · simp
    simpa only [show x+n.succ+1=x+1+n+1 by omega] using ih (x+1)

def input (e n : ℕ) := 0 :: (unary e ++ 0 :: (unary n ++ [0]))

theorem interpreter (P : ℕ → ℕ → Prop) (re : REPred (fun x : ℕ × ℕ => P x.2 x.1)) : ∃ c : Code, ∀ e n, (c.eval (input e n)).Dom ↔ P e n := by
  obtain ⟨c,h⟩ := checker P re
  refine ⟨.comp c (.comp countSecond (.comp .zero' countFirst)),fun e n => ?_⟩
  simp only [input,Code.comp_eval,first_eval,Nat.zero_add,Code.zero'_eval,
    Part.pure_eq_some,Part.bind_eq_bind,Part.bind_some,second_eval]
  simpa [second_eval] using h e n

end Hist
end FeedbackProof
end
