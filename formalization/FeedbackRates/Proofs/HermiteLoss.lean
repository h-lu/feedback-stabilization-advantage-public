module

public import FeedbackRates.Proofs.HermiteCompress

/-!
# Local ranks over one finite algebraic extension of a function field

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

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}
variable [Fintype ι] {F : ι → ι → Block r} {Z W : Matrix ι ι ℂ}

omit [Fintype ι] in
theorem compact (b : ∀ i j k, ‖(Z i j - W i j) * f.w k‖ ≤ exp H)
    (i j : ι × Fiber r) : ‖correct f Z W i j‖ ≤ exp H := by
  rw [correct,of_apply]
  split
  · exact b _ _ _
  simpa using (Real.exp_pos H).le

theorem deficit {Y : ℝ} (p : Cluster.short (unfoldBlocks F) D H) (d : charge x H D + 1 ≤ B)
    (v : 0 ≤ Y) (a : ∀ i j, acts f (F i j) (Z i j))
    (e : ∀ i j k, ‖(Z i j - W i j) * f.w k‖ ≤ exp (B-1-Y)) :
    Kummer.Estimate.approximates (value (unfoldBlocks F) x) B Y
      (W.rank + Fintype.card ι*r) := by
  refine ⟨_,correct f Z W,(sub_add_cancel _ _).symm,lost (row_rule a W),?_,?_⟩
  · intro i j
    refine (norm_sub_le _ _).trans ?_
    have y := at_real (p.2 i j) (p.1 i j) x
    rw [value_apply]
    have h : exp (B-1)+exp (B-1) ≤ exp B := by
      have r := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (B-1)).le
      rw [← Real.exp_add,sub_add_cancel] at r
      linarith only [r]
    exact (add_le_add (y.trans (Real.exp_le_exp.mpr (by linarith)))
      ((compact e i j).trans (Real.exp_le_exp.mpr (by linarith)))).trans h
  exact fun i j => (compact e i j).trans (Real.exp_le_exp.mpr (by linarith))

def loss (r : ℕ) := 4*(r+1)

theorem recover (b : comparison x (loss r) D j)
    (p : Cluster.short (unfoldBlocks F) D H) (d : charge x H D + 1 ≤ B)
    (u : 0 ≤ B) (s : score B (Fintype.card ι*(r+1)) ≤ D+(j:ℝ))
    (a : ∀ i j, acts f (F i j) (Z i j)) (k : Z.rank = Fintype.card ι)
    (e : ∀ i h v, ‖(Z i h - W i h) * f.w v‖ ≤ exp (B-1-accuracy (loss r) D j)) :
    3*Fintype.card ι ≤ 4*W.rank := by
  classical
  obtain ⟨z,l⟩ := exact_at a k
  have g := b (unfoldBlocks F) H B _ z p (by linarith) u (l.symm ▸ s)
    (deficit p d (by unfold accuracy; positivity) a e)
  rw [l] at g
  unfold loss at g
  push_cast at g
  have q : (1-(4*((r:ℝ)+1))⁻¹)*((Fintype.card ι:ℝ)*(r+1)) =
      (Fintype.card ι:ℝ) * r + 3*(Fintype.card ι:ℝ)/4 := by
    field_simp
    ring
  rw [q] at g
  have t : 3*(Fintype.card ι:ℝ) ≤ 4*W.rank := by linarith
  exact_mod_cast t
end Hermite
end LogMatrix
end FeedbackProof
end
