module

public import FeedbackRates.Proofs.BoundedLevels

/-!
# The exact response to any initial segment of halting events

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

variable [NeZero m] {a : ℝ}
  (U : Reader m B.State B.Instr) {z : Axis k → ℕ} {i : ℕ}

abbrev dim (k : ℕ) := size B.State (Axis k) (3*2)

instance (k : ℕ) : NeZero (B.dim k) := by
  have : Nonempty B.State := ⟨Prefix.start _ _⟩
  have g : 0 < Fintype.card B.State := Fintype.card_pos
  exact ⟨by simp [dim,size,Axis]⟩

def family (a : ℝ) (z : Axis k → ℕ) : Family m (B.dim k) :=
  U.lift (fun j : Axis k => level a γ k j.val) (B.block K z)

theorem lower_open (pa : 0 < a) (pg : 1 < γ)
    (rep : K.represents (fun e _ => halt e)) (j : Axis k) (g : ¬halt (z j)) :
    level a γ k j.val ≤ L (B.family K U a z) := by
  apply U.lowerL j (level_pos pa pg _ _) ‖K.u‖
  intro v
  obtain ⟨y,py,h⟩ := B.plane_survives j.val v
  refine ⟨simple K.u y,by rw [simple_norm,py,mul_one],?_⟩
  rw [on_simple,simple_norm]
  exact one_le_mul_of_one_le_of_one_le (B.event_survives K rep g v) h

theorem lower_feedback (pa : 0 < a) (pg : 1 < γ)
    (rep : K.represents (fun e _ => halt e))
    (j : Axis k) (g : ¬halt (z j)) (h : j.val%2 = 0) :
    level a γ k j.val ≤ F (B.family K U a z) := by
  obtain ⟨y,py,_⟩ := B.plane_survives j.val []
  apply U.lowerF j (level_pos pa pg _ _) (simple K.u y)
  intro v
  rw [on_simple,plane_even _ h,Matrix.one_mulVec,simple_norm,py,mul_one]
  exact B.event_survives K rep g v

theorem exact_open (r : U.Good B.l) (pa : 0 < a) (pg : 1 < γ)
    (rep : K.represents (fun e _ => halt e)) (b : i ≤ 2*k)
    (e : ∀ j : Axis k, halt (z j) ↔ j.val < i) :
    L (B.family K U a z) = level a γ k i := by
  let f := fun j : Axis k => level a γ k j.val
  obtain ⟨w,d⟩ := B.clear K r rep z f
  refine le_antisymm (Reader.upperL r (fun j => level_pos pa pg _ _) (level_pos pa pg _ _) w ?_)
    (B.lower_open K U pa pg rep ⟨i,by omega⟩ (fun l => (lt_irrefl i) ((e _).mp l)))
  intro x
  obtain ⟨y,h,g⟩ := d x
  exact ⟨fun j => simple K.u (y j),h,fun j u => level_anti pa pg _ (le_of_not_gt fun l => u
    (by simp only [g j ((e j).mpr l),simple_zero]))⟩

theorem exact_feedback (r : U.Good B.l) (pa : 0 < a) (pg : 1 < γ)
    (rep : K.represents (fun e _ => halt e)) (b : i ≤ 2*k)
    (e : ∀ j : Axis k, halt (z j) ↔ j.val < i) :
    F (B.family K U a z) = level a γ k (i+1) := by
  have le (j : Axis k) (s : i ≤ j.val) (t : j.val%2 = 0) :=
    B.lower_feedback K U pa pg rep j (fun l => s.not_gt ((e j).mp l)) t
  by_cases o : i%2 = 0
  · rw [level_even o,← B.exact_open K U r pa pg rep b e]
    apply le_antisymm (F_le_L _)
    rw [B.exact_open K U r pa pg rep b e]
    exact le ⟨i,by omega⟩ le_rfl o
  refine le_antisymm ?_ (le ⟨i+1,by omega⟩ (by simp) (by simp;omega))
  obtain ⟨w,d⟩ := B.clear K r rep z (fun j => level a γ k j.val)
  apply Reader.upperF r (by have := B.len;omega) (fun _ => level_pos pa pg _ _)
    (level_pos pa pg _ _)
  intro x
  obtain ⟨y,h,g⟩ := d x
  obtain ⟨C,p,c⟩ := B.simultaneous_blocks K pa pg (i := ⟨i,by omega⟩)
    (by simp;omega) z y (fun j l => g j ((e j).mpr l))
  exact ⟨w,_,C,h,p,c⟩

end Bundle

end Stack
end FeedbackProof
end
