module

public import FeedbackRates.Proofs.LevelScales

/-!
# Uniform control of every lower level under the same planar signal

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

variable {a : ℝ} {i : ℕ} {j : Axis k}

theorem scale_le {r s t C x : ℝ} {n : ℕ} (hr : 0 < r) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (p : r*t ≤ s) (b : x ≤ C*t^n) : r^n*x ≤ C*s^n := by
  calc
    _ ≤ r^n * (C*t^n) := mul_le_mul_of_nonneg_left b (pow_pos hr _).le
    _ = C*(r*t)^n := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr.le ht) p _) hc

theorem other_bound (pa : 0 < a) (pg : 1 < γ) (h : i < j.val)
    (w : Word B.n) (y : Vec 2) :
    level a γ k j.val ^ (w.length*B.l) * ‖(play (B.plane j.val) (B.signal i w)).mulVec y‖ ≤
      ‖y‖ * level a γ k (i+1) ^ (w.length*B.l) := by
  rcases B.other i j.val w with e|⟨g,e⟩
  · rw [e,Matrix.one_mulVec,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (level_pos pa pg _ _).le
      (level_anti pa pg _ h) _) (norm_nonneg _)
  rw [e]
  apply scale_le (level_pos pa pg _ _) (pow_nonneg (zero_le_one.trans pg.le) B.p)
    (norm_nonneg y) (level_gap pa pg (by omega) (B.separated_residues h g))
  rw [mul_comm]
  exact (pi_norm.apply_le _ _).trans (mul_le_mul_of_nonneg_right (B.growth w) (norm_nonneg _))

theorem simultaneous (pa : 0 < a) (pg : 1 < γ)
    {i : Axis k} (hi : i.val%2 = 1)
    (y : Axis k → Vec 2) (zero : ∀ j : Axis k, j.val < i.val → y j = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∃ w : Word B.n, w.length = t ∧ ∀ j : Axis k,
      level a γ k j.val ^ (t*B.l) *
        ‖(play (B.plane j.val) (B.signal i.val w)).mulVec (y j)‖ ≤
      C * level a γ k (i.val+1) ^ (t*B.l) := by
  obtain ⟨c,pc,b⟩ := B.feedback (y i)
  refine ⟨max c ‖y‖,le_max_of_le_left pc,fun t => ?_⟩
  obtain ⟨w,rfl,e⟩ := b t
  refine ⟨w,rfl,fun j => ?_⟩
  have p := pow_pos (level_pos pa pg k (i.val+1)) (w.length*B.l)
  rcases lt_trichotomy j.val i.val with l|l|l
  · rw [zero _ l,Matrix.mulVec_zero,norm_zero,mul_zero]
    exact mul_nonneg (le_max_of_le_left pc) p.le
  · obtain rfl := Fin.ext l
    rw [B.drive hi]
    exact (scale_le (level_pos pa pg _ _) (inv_pos.mpr (zero_lt_one.trans pg)).le pc
      (level_scaled (k := k) (a := a) pg (by omega) hi).le e).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) p.le)
  exact (B.other_bound pa pg l w _).trans (mul_le_mul_of_nonneg_right
    ((norm_le_pi_norm _ _).trans (le_max_right _ _)) p.le)

theorem simultaneous_blocks (pa : 0 < a) (pg : 1 < γ)
    {i : Axis k} (hi : i.val%2 = 1) (z : Axis k → ℕ)
    (y : Axis k → Vec 2) (zero : ∀ j : Axis k, j.val < i.val → y j = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∃ v : List B.Instr, v.length = t ∧ ∀ j : Axis k,
      level a γ k j.val ^ (t*B.l) *
        ‖(play (B.block K z j) v).mulVec (simple K.u (y j))‖ ≤
      C * level a γ k (i.val+1) ^ (t*B.l) := by
  obtain ⟨C,p,b⟩ := B.simultaneous pa pg hi y zero
  refine ⟨‖K.u‖*C,mul_nonneg (norm_nonneg _) p,fun t => ?_⟩
  obtain ⟨w,g,e⟩ := b t
  refine ⟨B.signal i.val w,by simp [signal,g],fun j => ?_⟩
  rw [on_simple,idle_event,Matrix.one_mulVec,simple_norm,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (e j) (norm_nonneg _)

end Bundle

end Stack
end FeedbackProof
end
