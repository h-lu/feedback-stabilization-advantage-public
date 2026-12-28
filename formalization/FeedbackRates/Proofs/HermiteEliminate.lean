module

public import FeedbackRates.Proofs.HermiteKernel

/-!
# Eliminating a single order at one frequency

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

variable {I : Finset (ι × ℕ)} {u : ι → ℝ} {c : ι × ℕ → ℝ} {S T : Finset ℝ}
variable {p : ι × ℕ}

def up (q : ι × ℕ) : ι × ℕ := (q.1,q.2+1)

def support (I : Finset (ι × ℕ)) (c : ι × ℕ → ℝ) : Prop :=
  ∀ q ∉ I, c q = 0

def step (u : ι → ℝ) (c : ι × ℕ → ℝ) (p q : ι × ℕ) : ℝ :=
  (u q.1 - u p.1) * c q + (↑(q.2+1:ℕ) : ℝ) * c (up q)

theorem step_support [DecidableEq ι] (h : lowers I) (t : topAt p I) (z : support I c) :
    support (I.erase p) (step u c p) := by
  intro q g
  by_cases e : q = p
  · subst q
    have r : up p ∉ I := fun m => (Nat.not_succ_le_self _) (t.2 _ m rfl)
    rw [step,z _ r,sub_self,zero_mul,mul_zero,add_zero]
  have m : q ∉ I := fun l => g (Finset.mem_erase.mpr ⟨e,l⟩)
  have r : up q ∉ I := fun g => m (by simpa [up] using h _ g (Nat.succ_pos q.2))
  rw [step,z _ r,z _ m,mul_zero,mul_zero,add_zero]

theorem shifted (h : lowers I) (z : support I c) (u : ι → ℝ) (j : ℕ) (y : ℝ) :
    ∑ q ∈ I, (↑(q.2+1:ℕ) : ℝ) * c (up q) * entry (u q.1) y q.2 j =
    ∑ q ∈ I, (q.2 : ℝ) * c q * entry (u q.1) y (q.2-1) j := by
  classical
  let f (q : ι × ℕ) := (q.2 : ℝ) * c q * entry (u q.1) y (q.2-1) j
  have a : Function.Injective (up (ι:=ι)) := by
    rintro ⟨i,j⟩ ⟨r,s⟩ e
    simpa [up] using e
  have b : ∑ q ∈ I.image up, f q = ∑ q ∈ I, f q := by
    calc
      _ = ∑ q ∈ I.image up ∪ I, f q := by
        apply Finset.sum_subset Finset.subset_union_left
        intro q w k
        have g := (Finset.mem_union.mp w).resolve_left k
        have l : q.2 = 0 := by
          by_contra! v
          apply k
          exact Finset.mem_image.mpr ⟨_,h _ g (Nat.pos_of_ne_zero v),
            by simp [up,Nat.sub_add_cancel (Nat.pos_of_ne_zero v)]⟩
        simp [f,l]
      _ = _ := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro q _ m
        simp [f,z _ m]
  rw [Finset.sum_image a.injOn] at b
  simpa [f,up] using b

theorem step_total [DecidableEq ι] (h : lowers I) (t : topAt p I) (z : support I c)
    (u : ι → ℝ) (j : ℕ) (y : ℝ) :
    total (I.erase p) u (step u c p) j y =
    total I u c (j+1) y - u p.1 * total I u c j y := by
  unfold total
  rw [Finset.sum_erase_eq_sub t.1,step_support h t z _ (Finset.notMem_erase _ _),
    zero_mul,sub_zero]
  simp only [step,add_mul,Finset.sum_add_distrib]
  rw [shifted h z,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [succ]
  ring
end Hermite
end LogMatrix
end FeedbackProof
end
