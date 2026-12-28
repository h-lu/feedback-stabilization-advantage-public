module

public import FeedbackRates.Proofs.StackRates

/-!
# Rational one-mode variation and computable records in every larger dimension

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

open Eff

theorem exact_event {z : ℕ → ℕ} (c : Computable z) (i : B.Instr) (u v : Fin 3) :
    Exact (fun x => B.event K (z x) i u v) := by
  cases i with
  | inr _ =>
    by_cases g : u = v <;> simp [event,Matrix.one_apply,g] <;> first | exact Exact.zero | exact Exact.one
  | inl i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [event,Kit.alphabet,Fin.snoc_last]
      obtain ⟨n,e⟩ := K.proj_int u v
      exact Exact.constant ⟨n,by simpa using e⟩
    | cast i =>
      simp only [event,Kit.alphabet,Fin.snoc_castSucc,K.set_initial (z _)]
      exact ((Exact.fixed (int_rat (K.integral_M 0))).put K.slot
        (Exact.nat (K.cinit.comp c))) i u v

theorem rational_plane (j : ℕ) (i : B.Instr) (u v : Fin 2) :
    ∃ q : ℚ, B.plane j i u v = q := by
  have g : ∃ q : ℚ, (1 : Mat 2) u v = q := by
    exact ⟨if u = v then 1 else 0,by split <;> simp_all [Matrix.one_apply]⟩
  cases i with
  | inl _ => exact g
  | inr i =>
    obtain ⟨w,i⟩ := i
    rw [plane]
    split
    · exact B.rat i u v
    exact g

theorem exact_block {z : ℕ → Axis k → ℕ} (c : ∀ j, Computable fun x => z x j)
    (j : Axis k) (i : B.Instr) (u v : Fin (3*2)) :
    Exact (fun x => B.block K (z x) j i u v) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective u
  obtain ⟨⟨l,y⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective v
  simp only [block,tensor_at]
  exact (B.exact_event K (c j) i a l).mul (Exact.constant (B.rational_plane j.val i b y))

theorem pad_exact {A : ℕ → Family m d} (c : fixedEntries A) (p : ℕ) :
    fixedEntries (fun x => extend (A x) (fun _ (_ : Fin p) => 0)) := by
  intro i u v
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    simp [extend,Matrix.reindex_apply] <;> first | exact c _ _ _ | exact Exact.zero

theorem from_exact {A : ℕ → Family m d} (c : fixedEntries A) (n : ℕ) : rational (A n) := by
  intro i u v
  obtain ⟨f,_,e⟩ := c i u v
  exact ⟨f n,(e n).symm⟩

variable [NeZero m] (U : Reader m B.State B.Instr)

def padded (a : ℝ) (p : ℕ) (z : Axis k → ℕ) :=
  extend (B.family K U a z) (fun _ (_ : Fin p) => 0)

theorem padded_inj (a : ℝ) (pa : 0 < a) (pg : 1 < γ) (r : U.Good B.l) (p : ℕ)
    (z : Axis k → ℕ) : Function.Injective (B.padded K U a p z) :=
  Block.injective_extend (U.lift_inj _ r _ (fun _ => level_pos pa pg _ _)) _

theorem padded_fixed (a : ℝ) (r : U.Good B.l) (p : ℕ) (z y : Axis k → ℕ)
    (i : Fin m) (g : i ≠ 0) :
    B.padded K U a p z i = B.padded K U a p y i := by
  unfold padded extend family
  rw [U.lift_fixed _ r _ (B.block K y) g]

theorem family_eq (a : ℝ) (p : ℕ) (z : Axis k → ℕ) :
    F (B.padded K U a p z) = F (B.family K U a z) ∧
      L (B.padded K U a p z) = L (B.family K U a z) :=
  ⟨Hierarchy.zero_pad true _ _,Hierarchy.zero_pad false _ _⟩

end Bundle

end Stack
end FeedbackProof
end
