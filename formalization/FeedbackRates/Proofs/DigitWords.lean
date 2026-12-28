module

public import FeedbackRates.Proofs.TileBijection

/-!
# Leading-one representations and exact append arithmetic

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

def Fits (b : ℕ) (w : List ℕ) := ∀ d ∈ w, d < b

variable {b i j : ℕ} {u v : List ℕ}

@[simp] theorem fits_nil : Fits b [] := by simp [Fits]

@[simp] theorem fits_cons : Fits b (i :: u) ↔ i < b ∧ Fits b u := by simp [Fits]

@[simp] theorem fits_append : Fits b (u ++ v) ↔ Fits b u ∧ Fits b v := by
  simp [Fits,or_imp,forall_and]

theorem digits_last (b i : ℕ) (u : List ℕ) :
    digits b (u ++ [i]) = b * digits b u + i := by simp [digits]

theorem numeral_last (b i : ℕ) (u : List ℕ) :
    numeral b (u ++ [i]) = b * numeral b u + i := by
  simp [numeral,digits_last,pow_succ]; ring

theorem numeral_append (b : ℕ) (u v : List ℕ) :
    numeral b (u ++ v) = b^v.length * numeral b u + digits b v := by
  induction v using List.reverseRecOn with
  | nil => simp [digits]
  | append_singleton v i ih =>
    rw [← List.append_assoc,numeral_last,ih,digits_last,List.length_append,List.length_singleton,
      pow_succ]
    ring

theorem numeral_pos (hb : 1 < b) (u : List ℕ) : 0 < numeral b u :=
  Nat.add_pos_left (pow_pos (by omega) _) _

theorem numeral_big (hb : 1 < b) (u : List ℕ) (i : ℕ) :
    1 < numeral b (u ++ [i]) := by
  rw [numeral_last]
  exact lt_of_lt_of_le (hb.trans_le (Nat.le_mul_of_pos_right _ (numeral_pos hb u)))
    (Nat.le_add_right _ _)

theorem recover (hb : 1 < b) (hu : Fits b u) (hv : Fits b v)
    (e : numeral b u = numeral b v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v i =>
      exact ((numeral_big hb v i).ne (by simpa [numeral,digits] using e)).elim
  | append_singleton u i ih =>
    induction v using List.reverseRecOn with
    | nil => exact ((numeral_big hb u i).ne (by simpa [numeral,digits] using e.symm)).elim
    | append_singleton v j =>
      simp at hu hv
      rw [numeral_last,numeral_last] at e
      have p : 0 < b := by omega
      have a := congrArg (· % b) e
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hu.2,Nat.mod_eq_of_lt hv.2] at a
      have g := congrArg (· / b) e
      simp only [Nat.mul_add_div p,Nat.div_eq_of_lt hu.2,Nat.div_eq_of_lt hv.2,Nat.add_zero] at g
      rw [ih hu.1 hv.1 g,a]

theorem recover_pair (hb : 1 < b) (hu : Fits b u) (hv : Fits b v)
    (l : (b : ℝ) ^ u.length = (b : ℝ) ^ v.length)
    (e : (digits b u : ℝ) = (digits b v : ℝ)) : u = v := by
  apply recover hb hu hv
  unfold numeral
  congr 1
  · exact_mod_cast l
  exact_mod_cast e

open Eff Computable
variable {T : Type} [Primcodable T] {z : T → List ℕ}

@[fun_prop] theorem cdigits (b : ℕ) (c : Computable z) :
    Computable fun x => digits b (z x) :=
  Eff.fold (g := fun _ n d => b*n + d) c (const 0) (by fun_prop)

@[fun_prop] theorem cnumeral (b : ℕ) (c : Computable z) :
    Computable fun x => numeral b (z x) :=
  natAdd (natPow (const _) (len c)) (cdigits b c)

end Hist
end FeedbackProof
end
