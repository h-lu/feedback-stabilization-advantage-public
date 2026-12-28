module

public import FeedbackRates.Proofs.UnaryMachine

/-!
# Finite control and repeated blocks in the simulator input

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

open PartrecToTM2

/-- The input after a choice of length n consists of the bottom mark, n identical
blocks, a separator, e identical blocks and a final separator. -/
def copies {α : Type} (b : List α) (n : ℕ) := (List.replicate n b).flatten

@[simp] theorem copies_zero {α : Type} (b : List α) : copies b 0 = [] := rfl

@[simp] theorem copies_succ {α : Type} (b : List α) (n : ℕ) :
    copies b (n+1) = b ++ copies b n := by simp [copies,List.replicate_succ]

theorem copies_append {α : Type} (b : List α) (n : ℕ) :
    copies b (n+1) = copies b n ++ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv => lhs; rw [copies_succ b (n+1),ih]
    rw [copies_succ,List.append_assoc]

theorem map_copies {α β : Type} (f : α → β) (b : List α) (n : ℕ) :
    (copies b n).map f = copies (b.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

def stream {α : Type} (a b : α) (n e : ℕ) :=
  copies [a,b] n ++ a :: (copies [a,b] e ++ [a])

/-- A finite restriction of a machine with finitely supported labels. -/
theorem restrict {Γ Q : Type} [Inhabited Γ] [Inhabited Q] (M : TM0.Machine Γ Q)
    (S : Finset Q) (h : TM0.Supports M S) :
    ∃ (_ : Inhabited S) (m : TM0.Machine Γ S),
      ∀ l, (TM0.eval m l).Dom ↔ (TM0.eval M l).Dom := by
  classical
  let inst : Inhabited S := ⟨⟨default,h.1⟩⟩
  let f : PointedMap Γ Γ := ⟨id,rfl⟩
  let g : PointedMap Q S :=
    ⟨fun q => if e : q ∈ S then ⟨q,e⟩ else default,by simp [show default ∈ S from h.1]; rfl⟩
  have sim := M.map_respects f f g Subtype.val h (fun _ => rfl)
    (fun q hq => by change q ∈ S at hq; simp [g,hq])
  refine ⟨inst,M.map f f g Subtype.val,fun l => ?_⟩
  have p : (TM0.init l).map f g = TM0.init l := by
    rw [TM0.map_init]
    change TM0.init (List.map id l) = TM0.init l (Λ := S)
    simp
  exact StateTransition.tr_eval_dom sim ⟨h.1,p⟩

local instance : Fintype K' :=
  ⟨{.main,.aux,.rev,.stack},by intro a; cases a <;> simp⟩

abbrev Track := TM2to1.Γ' K' (fun _ => Γ')

def slot (c : Γ') : Track := (false,Function.update (fun _ => none) K'.main (some c))
def marker : Track := (true,(slot .cons).2)

theorem unary_rev (n : ℕ) (w : List ℕ) :
    (trList (unary n ++ w)).reverse = (trList w).reverse ++ copies [Γ'.cons,Γ'.bit1] n := by
  induction n with
  | zero => simp [unary]
  | succ n ih =>
    rw [show unary (n+1) = 1 :: unary n from List.replicate_succ,copies_append _ n]
    simp [trList,show trNat 1 = [Γ'.bit1] from rfl,ih]

theorem input_rev (e n : ℕ) :
    (trList (input e n)).reverse = Γ'.cons :: stream Γ'.cons Γ'.bit1 n e := by
  simp [input,stream,unary_rev]

theorem initial (e n : ℕ) :
    TM2to1.trInit (Γ := fun _ => Γ') K'.main (trList (input e n)) =
      marker :: stream (slot .cons) (slot .bit1) n e := by
  rw [TM2to1.trInit,input_rev]
  change marker :: List.map slot (stream Γ'.cons Γ'.bit1 n e) = _
  simp [stream,map_copies]

abbrev sim2 : Λ' → TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ') := tr

theorem start_sim (c : ToPartrec.Code) (v : List ℕ) :
    let _ : Inhabited Λ' := ⟨trNormal c .halt⟩
    (TM2.eval sim2 K'.main (trList v)).Dom ↔ (c.eval v).Dom := by
  let : Inhabited Λ' := ⟨trNormal c .halt⟩
  have p : TM2.init (Λ := Λ') (Γ := fun _ => Γ') (σ := Option Γ') K'.main (trList v) =
      PartrecToTM2.init c v := by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext i
    cases i <;> rfl
  exact show (StateTransition.eval (TM2.step sim2) _).Dom ↔ _ from by
    rw [p,tr_eval]
    rfl

theorem finite_interpreter (P : ℕ → ℕ → Prop) (re : REPred (fun x : ℕ × ℕ => P x.2 x.1)) :
    ∃ (Γ Q : Type) (_ : Inhabited Γ) (_ : Inhabited Q) (_ : Fintype Γ) (_ : Fintype Q)
      (M : TM0.Machine Γ Q) (z a b : Γ),
      ∀ e n, (TM0.eval M (z :: stream a b n e)).Dom ↔ P e n := by
  obtain ⟨c,h⟩ := interpreter P re
  let : Inhabited Λ' := ⟨trNormal c .halt⟩
  let M := TM2to1.tr sim2
  have hs := TM1to0.tr_supports M (TM2to1.tr_supports sim2
    (PartrecToTM2.tr_supports c .halt))
  obtain ⟨i,m,r⟩ := restrict (TM1to0.tr M) _ hs
  exact ⟨Track,_,inferInstance,i,inferInstance,inferInstance,m,marker,slot .cons,slot .bit1,
    fun e n => by
      rw [r,TM1to0.tr_eval,← initial,TM2to1.tr_eval_dom]
      exact (start_sim c (input e n)).trans (h e n)⟩

end Hist
end FeedbackProof
end
