module

public import FeedbackRates.Proofs.PrefixReader

/-!
# Embedding the instruction alphabet and reading a fixed-length payload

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

namespace Prefix

variable [NeZero m]

theorem unfinished (f : Word m → List I) (x : Word m) (a : Fin m) (ha : a ≠ 0)
    (hx : (a :: x).length < n+2) :
    (reader f n).dest (start m n) (a :: x) = ⟨a :: x,hx⟩ ∧
      (reader f n).run (start m n) (a :: x) = [] := by
  induction x using List.reverseRecOn with
  | nil =>
    constructor
    · exact Subtype.ext (by simp [Reader.dest,reader,step_root,ha])
    simp [Reader.run,reader,start]
  | append_singleton x i ih =>
    rw [← List.cons_append,List.length_append,List.length_singleton] at hx
    have g : (a :: x).length < n+2 := by omega
    obtain ⟨e,b⟩ := ih g
    simp only [← List.cons_append,Reader.dest_append,Reader.run_append,e,b]
    simp only [Reader.dest,Reader.run]
    constructor
    · apply Subtype.ext
      simp only [reader,next,dite_eq_left hx]
      simp
    simp only [reader,hx.ne];simp

theorem completed (f : Word m → List I) {a : Fin m} (ha : a ≠ 0)
    (x : Fin n → Fin m) :
    ∃ w, w.length = n+2 ∧ (reader f n).dest (start m n) w = start m n ∧
       (reader f n).run (start m n) w = f (a :: List.ofFn x) := by
  obtain ⟨e,b⟩ := unfinished (n := n) f (List.ofFn x) a ha (by simp)
  refine ⟨(a :: List.ofFn x) ++ [0],by simp,?_⟩
  rw [Reader.dest_append,Reader.run_append,e,b]
  simp [Reader.dest,Reader.run,reader,next]

theorem capacity [Fintype I] (hm : 2 ≤ m) (h : Fintype.card I ≤ m^n) :
    ∃ U : Reader m (Prefix m n) I, U.Good (n+2) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin n → Fin m) by simpa [Fintype.card_fun])
  let a : Fin m := ⟨1,hm⟩
  let v (i : I) := a :: List.ofFn (g i)
  have b : Function.Injective v := by
    intro i j e
    exact g.injective (List.ofFn_injective (List.cons.inj e).2)
  let f : Word m → List I := Function.extend v (fun i => [i]) (fun _ => [])
  refine ⟨reader f n,⟨List.replicate (n+2) 0,fun s => reset _ _ (by omega)⟩,
    ?_,?_,next_inj,?_,?_⟩
  · exact Subtype.ext (by simp [reader,next,start])
  · intro i; simp [reader,start]
  · intro s i hi; simp [reader,hi]
  intro i
  have t := completed f (show a ≠ 0 by simp [a,Fin.ext_iff]) (g i)
  have hf : f (a :: List.ofFn (g i)) = [i] := b.extend_apply _ _ _
  rw [hf] at t
  exact t

end Prefix

end Stack
end FeedbackProof
end
