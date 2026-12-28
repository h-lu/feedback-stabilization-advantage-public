module

public import FeedbackRates.Proofs.Model
public import Mathlib.Data.List.Count

/-!
# Counting occurrences by positions at the two ends of a word

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Subseq
open List
variable {u v w ξ : Word 2} {a b i j n : ℕ}

theorem front (a b : Fin 2) (u v : Word 2) :
    multiplicity (a::u) (b::v) = multiplicity (a::u) v +
      if a = b then multiplicity u v else 0 := by
  unfold multiplicity
  rw [(sublists_cons_perm_append b v).count_eq,count_append]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl,count_map_of_injective _ _ cons_injective]
  rw [ite_eq_right h]
  congr 1
  apply count_eq_zero_of_not_mem
  simp [Ne.symm h]

theorem back (a b : Fin 2) (u v : Word 2) :
    multiplicity (u ++ [a]) (v ++ [b]) = multiplicity (u ++ [a]) v +
      if a = b then multiplicity u v else 0 := by
  unfold multiplicity
  rw [sublists_concat,count_append]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    exact congrArg (_ + ·) (count_map_of_injective _ (fun t : Word 2 => t ++ [a])
      (fun _ _ e => append_cancel_right e) u)
  rw [ite_eq_right h]
  congr 1
  apply count_eq_zero_of_not_mem
  rintro e
  obtain ⟨r,_,q⟩ := mem_map.mp e
  exact h (cons.inj (append_inj_right' q.symm rfl)).1

@[simp] theorem empty_input (a : Fin 2) (u : Word 2) :
    multiplicity (a::u) [] = 0 := by simp [multiplicity]

@[simp] theorem empty_pattern (u : Word 2) : multiplicity [] u = 1 := by
  induction u with
  | nil => simp [multiplicity]
  | cons i u ih =>
    unfold multiplicity at *
    rw [(sublists_cons_perm_append i u).count_eq,count_append,ih,count_eq_zero_of_not_mem]
    simp

theorem present : 0 < multiplicity ξ w ↔ ξ <+ w := by
  rw [multiplicity,count_pos_iff,mem_sublists]

theorem absent (h : multiplicity ξ w = 0) (p : ξ <+ u) : multiplicity u w = 0 := by
  by_contra! b
  exact (present.mpr (p.trans (present.mp (Nat.pos_of_ne_zero b)))).ne' h

theorem skip_front (x y : Fin 2) (h : x ≠ y) (u v : Word 2) (b : ℕ) :
    multiplicity (x::u) (replicate b y ++ v) = multiplicity (x::u) v := by
  induction b with
  | zero => rfl
  | succ n ih => simp only [replicate_succ,cons_append,front,ite_eq_right h,add_zero,ih]

theorem skip_back (x y : Fin 2) (h : x ≠ y) (u v : Word 2) (b : ℕ) :
    multiplicity (u ++ [x]) (v ++ replicate b y) = multiplicity (u ++ [x]) v := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ',← append_assoc,back,ite_eq_right h,add_zero,ih]

theorem take_front (x : Fin 2) (u v : Word 2) (b : ℕ)
    (h : ∀ n, multiplicity u (replicate n x ++ v) = multiplicity u v) :
    multiplicity (x::u) (replicate b x ++ v) =
      multiplicity (x::u) v + b*multiplicity u v := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ,cons_append,front,ite_eq_left rfl,h,ih,Nat.succ_mul,add_assoc]

@[simp] theorem alt_zero : alternating 0 = [] := rfl
theorem alt_succ (k : ℕ) : alternating (k+1) = 1 :: 0 :: alternating k := by
  simp [alternating,replicate_succ]

theorem alt_end (k : ℕ) : alternating (k+1) = alternating k ++ [1,0] := by
  simp [alternating,replicate_succ']

def extra (i : Fin k) : Word 2 :=
  alternating (i.val+1) ++ [0] ++ alternating (k-(i.val+1))

theorem longer (i : Fin k) : alternating k <+ extra i := by
  have e : alternating k = alternating (i.val+1) ++ alternating (k-(i.val+1)) := by
    unfold alternating
    rw [← flatten_append,← replicate_add,Nat.add_sub_of_le i.isLt]
  rw [extra,e]
  exact (sublist_append_left _ _).append_right _

theorem extra_zero : extra (0 : Fin (k+1)) = 1 :: 0 :: 0 :: alternating k := by
  simp [extra,alt_succ]

theorem extra_succ (i : Fin k) : extra i.succ = 1 :: 0 :: extra i := by
  simp only [extra,Fin.val_succ,alt_succ (i.val+1),cons_append,Nat.succ_sub_succ_eq_sub]

theorem extra_head (i : Fin k) : ∃ v, extra i = 1 :: v := by
  simp [extra,alt_succ]

theorem extra_tail (i : Fin k) : ∃ v, extra i = v ++ [0] := by
  unfold extra
  cases k-(i.val+1) with
  | zero => exact ⟨alternating (i.val+1),by simp⟩
  | succ n =>
    rw [alt_end n]
    exact ⟨(alternating (i.val+1) ++ [0]) ++ alternating n ++ [1],by simp [append_assoc]⟩

end Subseq
end FeedbackProof
end
