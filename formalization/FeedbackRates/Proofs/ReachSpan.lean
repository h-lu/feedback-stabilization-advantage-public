module

public import FeedbackRates.Proofs.BlockWitness

/-!
# A finite word bound for the vanishing of all pairings

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Vanish
open Couple Matrix
variable {A : Family 2 d} {a b : Fin d} {x y l v : Vec d} {n : ℕ}

def reach (A : Family 2 d) (x : Vec d) (n : ℕ) :=
  Submodule.span ℝ {u | ∃ w : Word 2, w.length ≤ n ∧ (prod A w).mulVec x = u}

theorem reach_mem {w : Word 2} (h : w.length ≤ n) :
    (prod A w).mulVec x ∈ reach A x n := Submodule.subset_span ⟨w,h,rfl⟩

theorem reach_mono (A : Family 2 d) (x : Vec d) : Monotone (reach A x) := by
  intro i j g
  exact Submodule.span_mono (by rintro _ ⟨w,h,rfl⟩; exact ⟨w,h.trans g,rfl⟩)

theorem stabilizes (A : Family 2 d) (x : Vec d) :
    ∃ n ≤ d, reach A x n = reach A x (n+1) := by
  by_contra! h
  have b (n : ℕ) (t : n ≤ d+1) : n ≤ Module.finrank ℝ (reach A x n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have l : reach A x n < reach A x (n+1) :=
        lt_of_le_of_ne (reach_mono A x (Nat.le_succ n)) (h n (by omega))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt l))
  have z := (b _ le_rfl).trans (Submodule.finrank_le _)
  simp at z

theorem invariant (e : reach A x n = reach A x (n+1)) (i : Fin 2) :
    ∀ u ∈ reach A x n, (A i).mulVec u ∈ reach A x n := by
  have g : reach A x n ≤ (reach A x n).comap (A i).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,l,rfl⟩
    change (A i).mulVec ((prod A w).mulVec x) ∈ reach A x n
    have u := reach_mem (A := A) (x := x) (n := n+1) (w := w ++ [i]) (by simpa using l)
    rw [e]
    simpa only [prod_append,prod_cons,prod_nil,one_mul,← mulVec_mulVec] using u
  exact fun _ k => g k

theorem all_reached (A : Family 2 d) (x : Vec d) (w : Word 2) :
    (prod A w).mulVec x ∈ reach A x d := by
  obtain ⟨n,h,g⟩ := stabilizes A x
  apply reach_mono A x h
  induction w using List.reverseRecOn with
  | nil => exact reach_mem (by simp)
  | append_singleton w i ih =>
    rw [prod_append,prod_cons,prod_nil,one_mul,← mulVec_mulVec]
    exact invariant g i _ ih

theorem finite_test (A : Family 2 d) (l v : Vec d) :
    (∀ w : Word 2, dotProduct l ((prod A w).mulVec v) = 0) ↔
    (∀ w : Word 2, w.length ≤ d → dotProduct l ((prod A w).mulVec v) = 0) := by
  refine ⟨fun h w _ => h w,fun h w => ?_⟩
  have g (x) (k : x ∈ reach A v d) : dotProduct l x = 0 := by
    unfold reach at k
    induction k using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u,l,rfl⟩ := hy
      exact h u l
    | zero => rw [dotProduct_zero]
    | add _ _ _ _ e t => rw [dotProduct_add,e,t,add_zero]
    | smul _ _ _ e => rw [dotProduct_smul,e,smul_zero]
  exact g _ (all_reached _ _ _)

end Vanish
end FeedbackProof
end
