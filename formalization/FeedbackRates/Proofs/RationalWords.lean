module

public import FeedbackRates.Proofs.RowChoices
public import FeedbackRates.Proofs.Formulas

/-!
# Finite word enumeration and exact matrix products in variable dimensions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LinearTest
open Eff Computable
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

abbrev Letters := List ℕ
abbrev ArrayQ := List Row

def spell (w : Word m) := w.map Fin.val

def versions (m : ℕ) : ℕ → List Letters
  | 0 => [[]]
  | n+1 => [] :: (List.range m).flatMap fun i => (versions m n).map (i :: ·)

def catalog (m n : ℕ) := (versions m n).filter (fun l => l != [])

theorem versions_iff (w : Letters) (m n : ℕ) :
    w ∈ versions m n ↔ ∃ v : Word m, v.length ≤ n ∧ spell v = w := by
  induction n generalizing w with
  | zero => simp [versions,spell,eq_comm]
  | succ n ih =>
    rw [versions,List.mem_cons,List.mem_flatMap]
    constructor
    · rintro (rfl|⟨i,hi,h⟩)
      · exact ⟨[],by simp,rfl⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,b,rfl⟩ := (ih t).mp ht
      exact ⟨⟨i,List.mem_range.mp hi⟩::v,Nat.succ_le_succ b,rfl⟩
    rintro ⟨_|⟨i,v⟩,b,rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨i,List.mem_range.mpr i.isLt,List.mem_map.mpr
      ⟨spell v,(ih _).mpr ⟨v,Nat.le_of_succ_le_succ b,rfl⟩,rfl⟩⟩

theorem catalog_iff (w : Letters) (m n : ℕ) :
    w ∈ catalog m n ↔ ∃ v : Word m, v ≠ [] ∧ v.length ≤ n ∧ spell v = w := by
  simp only [catalog,List.mem_filter,versions_iff,bne_iff_ne]
  constructor
  · rintro ⟨⟨v,b,rfl⟩,h⟩
    exact ⟨v,fun e => h (by rw [e]; rfl),b,rfl⟩
  rintro ⟨v,h,b,rfl⟩
  exact ⟨⟨v,b,rfl⟩,by simpa [spell]⟩

@[fun_prop] theorem cversions {u v : X → ℕ} (hu : Computable u) (hv : Computable v) :
    Computable fun x => versions (u x) (v x) := by
  apply recur (a := fun x n => versions (u x) n)
    (step := fun t => [] :: (List.range (u t.1)).flatMap fun i => t.2.2.map (i :: ·))
    hv (const [[]]) _ (fun _ _ => by rw [versions])
  apply Eff.cons (const [])
  apply Eff.flatMap (listRange (hu.comp fst))
  apply Eff.map ((snd.comp snd).comp fst)
  exact Eff.cons (snd.comp fst) snd

@[fun_prop] theorem ccatalog {u v : X → ℕ} (hu : Computable u) (hv : Computable v) :
    Computable fun x => catalog (u x) (v x) := by
  have e (l : List Letters) : l.filter (fun w => w != []) =
      l.flatMap (fun w => if w = [] then [] else [w]) := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      by_cases h : w = [] <;> simp [h,ih]
  simp only [catalog,e]
  apply Eff.flatMap (cversions hu hv)
  exact Eff.choose (Eff.eq snd (const [])) (const []) (Eff.cons snd (const []))

def entryQ (Q : ArrayQ) (i j : ℕ) := atQ (Q[i]?.getD []) j

def array (d : ℕ) (f : ℕ → ℕ → ℚ) : ArrayQ := tab d fun i => tab d (f i)

theorem entry_array {i j : ℕ} (hi : i < d) (hj : j < d) (f : ℕ → ℕ → ℚ) :
    entryQ (array d f) i j = f i j := by
  rw [entryQ,array,lookup hi,atQ,lookup hj]

def idQ (d : ℕ) := array d (fun j l => if j = l then 1 else 0)

def next (z : Input) (Q : ArrayQ) (i : ℕ) :=
  array z.2.1 fun j l => ∑ k ∈ Finset.range z.2.1, cell z i j k * entryQ Q k l

def matrix (z : Input) (w : Letters) := w.foldl (next z) (idQ z.2.1)

theorem matrix_eq (z : Input) (w : Word z.1) (i j : Fin z.2.1) :
    (entryQ (matrix z (spell w)) i j : ℝ) = prod (read z) w i j := by
  induction w using List.reverseRecOn generalizing i j with
  | nil => simp [matrix,spell,idQ,entry_array i.isLt j.isLt,Matrix.one_apply,Fin.val_inj,apply_ite Rat.cast]
  | append_singleton w k ih =>
    rw [show matrix z (spell (w ++ [k])) = next z (matrix z (spell w)) k by
      simp [matrix,spell],next,entry_array i.isLt j.isLt,prod_append,prod_cons,prod_nil,
      Matrix.one_mul,Matrix.mul_apply,← Fin.sum_univ_eq_sum_range]
    push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [ih]; rfl


@[fun_prop] theorem centryQ {Q : X → ArrayQ} {i j : X → ℕ}
    (h : Computable Q) (hi : Computable i) (hj : Computable j) :
    Computable fun x => entryQ (Q x) (i x) (j x) := catQ (getD (get h hi) (const [])) hj

theorem carray {d : X → ℕ} {g : X → ℕ → ℕ → ℚ} (h : Computable d)
    (b : Computable fun t : X × ℕ × ℕ => g t.1 t.2.1 t.2.2) :
    Computable fun x => array (d x) (g x) := by
  unfold array
  apply table h
  apply table (h.comp fst)
  exact b.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))

@[fun_prop] theorem cidQ : Computable idQ := by
  unfold idQ
  apply carray Computable.id
  exact Eff.choose (Eff.eq (fst.comp snd) (snd.comp snd)) (const 1) (const 0)

@[fun_prop] theorem cnext {z : X → Input} {Q : X → ArrayQ} {i : X → ℕ}
    (hz : Computable z) (h : Computable Q) (hi : Computable i) :
    Computable fun x => next (z x) (Q x) (i x) := by
  unfold next
  apply carray (fst.comp (snd.comp hz))
  apply sumQ (by fun_prop)
  apply qMul
  · apply ccell <;> fun_prop
  apply centryQ <;> fun_prop

@[fun_prop] theorem cmatrix {z : X → Input} {w : X → Letters} (hz : Computable z)
    (hw : Computable w) : Computable fun x => matrix (z x) (w x) := by
  unfold matrix
  exact Eff.fold hw (cidQ.comp (fst.comp (snd.comp hz)))
    (cnext (hz.comp fst) (fst.comp snd) (snd.comp snd))

end LinearTest
end FeedbackProof
end
