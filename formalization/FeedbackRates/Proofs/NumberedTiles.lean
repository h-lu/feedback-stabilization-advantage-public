module

public import FeedbackRates.Proofs.ChoiceLoop

/-!
# Numbering a fixed finite alphabet, with a computable initial string

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

/-- Stop, start, and separator are numbered 0, 1, and 2. -/
structure Kit (k : ℕ) where
  b : ℕ
  r : Fin k
  j : Fin k
  x : Fin k → List ℕ
  y : ℕ → Fin k → List ℕ
  base : 2 < b
  ne : r ≠ j
  xr : x r = [1]
  xj : x j = [2]
  yj : ∀ e, y e j = [2]
  const : ∀ i, i ≠ r → ∀ e, y e i = y 0 i
  comp : Computable fun e => y e r
  fresh : ∀ i, (2 ∈ x i → i = j) ∧ (1 ∈ x i → i = r) ∧ ∀ e, 1 ∉ y e i
  data : ∀ e i, x i ≠ [] ∧ y e i ≠ [] ∧ ∀ n ∈ x i ++ y e i, n < b
  inj : ∀ e, Function.Injective fun i => (x i,y e i)

namespace Kit
variable (K : Kit k)

def sol (e : ℕ) := {w | history 2 0 K.x (K.y e) w}

def represents (P : ℕ → ℕ → Prop) :=
  ∀ e, ∃ f : Word k → ℕ, BijOn f (K.sol e) {n | P e n} ∧ ∀ w, f w ≤ w.length

end Kit

theorem tape_flat (x : Fin k → List ℕ) (w : Word k) :
    tape x w = w.flatMap x := by
  unfold tape
  induction w <;> simp [*]

theorem tape_append (x : Fin k → List ℕ) (w v : Word k) :
    tape x (w ++ v) = tape x w ++ tape x v := by simp [tape_flat]

@[simp] theorem tape_cons (x : Fin k → List ℕ) (i : Fin k) (w : Word k) :
    tape x (i :: w) = x i ++ tape x w := by simp [tape_flat]
@[simp] theorem tape_nil (x : Fin k → List ℕ) : tape x [] = [] := rfl

namespace Setup
open Computable Mark
variable {Γ Q : Type} [Fintype Γ] [Fintype Q]

def digit (a : Mark Γ Q) : ℕ :=
  match a with
  | .stop => 0
  | .start => 1
  | .sep => 2
  | z => (Fintype.equivFin (Mark Γ Q) z).val + 3

theorem inj_digit : Function.Injective (digit (Γ := Γ) (Q := Q)) := by
  intro x y
  cases x <;> cases y <;> simp [digit,← Fin.ext_iff]

theorem digit_lt (a : Mark Γ Q) : digit a < Fintype.card (Mark Γ Q) + 3 := by
  cases a <;> simp [digit]

theorem good (a : List (Mark Γ Q)) :
    (1 ∈ a.map digit ↔ start ∈ a) ∧ (2 ∈ a.map digit ↔ sep ∈ a) := by
  have h (i : Mark Γ Q) : digit i ∈ a.map digit ↔ i ∈ a := by
    simp [inj_digit.eq_iff]
  exact ⟨h .start,h .sep⟩

abbrev size (Γ Q : Type) [Fintype Γ] [Fintype Q] := Fintype.card (Tile Γ Q)

def enumTile : Fin (size Γ Q) ≃ Tile Γ Q := (Fintype.equivFin _).symm

variable [Inhabited Q] (U : Setup Γ Q)

theorem init_comp : Computable (fun e => (U.beginAt 0 e).map digit) := by
  let f : Γ → ℕ := fun a => digit (Q := Q) (cell (some a))
  have c : Computable (fun e => copies [f U.a,f U.b] e) :=
    Eff.recur (a := fun (_ : ℕ) n => copies [f U.a,f U.b] n)
      (step := fun x => [f U.a,f U.b] ++ x.2.2) Computable.id (const [])
      (Eff.append (const _) (snd.comp snd)) (fun _ _ => copies_succ _ _)
  have a : Computable (fun e => (stream U.a U.b 0 e).map f) := by
    have b := Eff.append (const [f U.a]) (Eff.append c (const [f U.a]))
    simpa [stream,map_copies] using b
  have u := Eff.append (const [digit (Q := Q) (Γ := Γ) (.cell none),digit (Q := Q)
      (Γ := Γ) (.head .loop)]) (Eff.append a (const [digit (Γ := Γ) (Q := Q) (.cell none)]))
  simpa [beginAt,tapeOf,sides,List.map_map,Function.comp_def,f] using u

variable [Inhabited Γ]

def book : Kit (size Γ Q) where
  b := Fintype.card (Mark Γ Q) + 3
  r := enumTile.symm .start
  j := enumTile.symm .sep
  x i := (X (enumTile i)).map digit
  y e i := (U.Y e (enumTile i)).map digit
  base := by omega
  ne := by simp
  xr := by simp [X,digit]
  xj := by simp [X,digit]
  yj e := by simp [Y,digit]
  const i h e := by
    have a : enumTile (Γ := Γ) (Q := Q) i ≠ .start := by
      simpa [Equiv.eq_symm_apply] using h
    cases b : enumTile i <;> first | rfl | exact (a b).elim
  comp := by simpa [Y] using U.init_comp
  fresh i := by
    refine ⟨fun p => ?_,fun p => ?_,fun e p => ?_⟩
    · exact (Equiv.eq_symm_apply _).mpr ((top_data _).2.1.mp ((good _).2.mp p))
    · exact (Equiv.eq_symm_apply _).mpr ((top_data _).2.2.1.mp ((good _).1.mp p))
    exact (U.bottom_data e _).2.2 ((good _).1.mp p)
  data e i := by
    refine ⟨by simpa using (top_data (enumTile i)).1,
      by simpa using (U.bottom_data e (enumTile i)).1,fun n hn => ?_⟩
    rw [← List.map_append] at hn
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hn
    exact digit_lt x
  inj e := by
    intro i j h
    apply enumTile.injective
    apply U.distinct e
    have p := List.map_injective_iff.mpr (inj_digit (Γ := Γ) (Q := Q))
    exact Prod.ext (p (congrArg Prod.fst h)) (p (congrArg Prod.snd h))

end Setup

end Hist
end FeedbackProof
end
