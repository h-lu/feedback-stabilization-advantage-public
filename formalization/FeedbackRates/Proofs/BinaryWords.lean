module

public import FeedbackRates.Proofs.BinaryShift

/-!
# Length bounds and exact action of complete and incomplete codes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Bits
variable {A : Family (k+2) d} {q : Fin (k+1)}

theorem decode (A : Family (k+2) d) (w : Word 2) :
    ∃ (v : Word (k+2)) (p : Fin (k+1)),
      w.length ≤ (k+1)*v.length+p.val ∧
      ∀ x, (prod (prefixPair A) w).mulVec (place 0 x) =
        place p ((prod A v).mulVec x) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],0,by simp,by simp⟩
  | append_singleton w i ih =>
    obtain ⟨v,p,h,e⟩ := ih
    fin_cases i
    · refine ⟨v ++ [p.castSucc],0,?_,?_⟩
      · simp only [List.length_append,List.length_singleton,Nat.mul_succ,Fin.val_zero]
        omega
      intro x
      simp [prod_act,e,zero_place]
    by_cases a : p = Fin.last k
    · subst p
      refine ⟨v ++ [Fin.last (k+1)],0,?_,?_⟩
      · simp only [List.length_append,List.length_singleton,Nat.mul_succ,Fin.val_zero]
        omega
      intro x
      simp [prod_act,e,one_last]
    have b : p.val + 1 < k+1 := by
      simp [Fin.ext_iff] at a
      omega
    let r : Fin (k+1) := ⟨_,b⟩
    refine ⟨v,r,?_,?_⟩
    · simp only [List.length_append,List.length_singleton,r]
      omega
    intro x
    rw [prod_act,e]
    simpa using one_next A (p := r) (q := p) rfl ((prod A v).mulVec x)

theorem reach (A : Family (k+2) d) (p : Fin (k+1)) :
    ∃ w : Word 2, ∀ x, (prod (prefixPair A) w).mulVec (place 0 x) = place p x := by
  obtain ⟨n,hn⟩ := p
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨w,h⟩ := ih (by omega)
    refine ⟨w ++ [1],fun x => ?_⟩
    rw [prod_act,h]
    simpa using one_next A (p := ⟨n+1,hn⟩) (q := ⟨n,by omega⟩) rfl x

theorem letter (A : Family (k+2) d) (i : Fin (k+2)) :
    ∃ w : Word 2, 0 < w.length ∧ ∀ x, (prod (prefixPair A) w).mulVec (place 0 x) =
      place 0 ((A i).mulVec x) := by
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨w,h⟩ := reach A (Fin.last k)
    exact ⟨w ++ [1],by simp,by simp [prod_act,h,one_last]⟩
  | cast i =>
    obtain ⟨w,h⟩ := reach A i
    exact ⟨w ++ [0],by simp,by simp [prod_act,h,zero_place]⟩

theorem encode (A : Family (k+2) d) (v : Word (k+2)) :
    ∃ w : Word 2, v.length ≤ w.length ∧ ∀ x,
      (prod (prefixPair A) w).mulVec (place 0 x) = place 0 ((prod A v).mulVec x) := by
  induction v with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons i v ih =>
    obtain ⟨w,h,e⟩ := ih
    obtain ⟨u,a,b⟩ := letter A i
    refine ⟨u ++ w,?_,fun x => ?_⟩
    · simp only [List.length_cons,List.length_append]
      omega
    rw [prod_act,b,e,prod_cons,Matrix.mulVec_mulVec]

end Bits
end FeedbackProof
end
