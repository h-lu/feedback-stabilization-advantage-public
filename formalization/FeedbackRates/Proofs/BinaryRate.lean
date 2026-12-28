module

public import FeedbackRates.Proofs.ThreeLayers

/-!
# Unique optimal frequency and critical exterior coordinates of the binary pair

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Binary
open Subseq Pivot
variable (P : Counter d) (l : Vec d) (w u : Word 2)

open Tri

theorem critical_rate : critical (B P l) 0 (last d) ∧ optimum (B P l) (1/2) ∧ L (B P l) = 1 := by
  obtain ⟨h,g,_⟩ := positive P l
  have p := Real.log_pos (show 1 < (4:ℝ) by norm_num)
  have n := Real.log_neg (show 0 < (1/2:ℝ) by norm_num) (by norm_num)
  have e : Real.log (1/4) = -Real.log 4 := by rw [one_div,Real.log_inv]
  have start (q : ℝ) : line (B P l) 0 q = (1-2*q) * Real.log 4 := by
    rw [line,left_zero,left_one,abs_of_pos (by norm_num),abs_of_pos (by norm_num),e]
    ring
  have stop (q : ℝ) : line (B P l) (last d) q = (2*q-1) * Real.log 4 := by
    rw [line,right_zero,right_one,abs_of_pos (by norm_num),abs_of_pos (by norm_num),e]
    ring
  have less (i : Fin d) : line (B P l) (mid i) (1/2) < 0 := by
    rw [line,center_zero,center_one,abs_of_pos (by norm_num),abs_one,Real.log_one]
    linarith
  have z : roof (B P l) (1/2) = 0 := by
    have lo := below (B P l) (1/2) 0
    rw [start] at lo
    obtain ⟨i,hi⟩ := active (B P l) (1/2)
    refine le_antisymm ?_ (by linarith)
    rw [← hi]
    clear hi
    induction i using layers_ind
    · rw [start]; linarith
    · exact (less _).le
    rw [stop]; linarith
  have f : line (B P l) 0 (1/2) = roof (B P l) (1/2) := by rw [start,z];ring
  have j : line (B P l) (last d) (1/2) = roof (B P l) (1/2) := by rw [stop,z];ring
  have a : line (B P l) 0 1 < line (B P l) 0 0 := by rw [start,start];linarith
  have b : line (B P l) (last d) 0 < line (B P l) (last d) 1 := by rw [stop,stop];linarith
  have op : optimum (B P l) (1/2) := by
    refine ⟨by norm_num,fun q _ => ?_⟩
    by_cases eq : q = 1/2
    · rw [eq]
    exact (sharp f j a b eq).le
  refine ⟨⟨g,h,order,1/2,by norm_num,op,fun q k => ?_,a.ne',b.ne,f,j,?_⟩,op,?_⟩
  · exact by_contra fun neq => (sharp f j a b neq).not_ge (k.2 _ op.1)
  · rw [z]
    intro i x y
    induction i using layers_ind
    · contradiction
    · exact less _
    contradiction
  apply Real.log_injOn_pos (Plane.regular_L g) (show 0 < (1:ℝ) by norm_num)
  rw [← logL g h op,z,Real.log_one]

abbrev T := normalizedBlock (B P l) 0 (last d)

theorem t_zero : T P l 0 = layers 16 ((2 : ℝ) • P.A 0) 0 P.v := by
  ext i j
  rw [T,normalizedBlock,Matrix.of_apply,ite_eq_left
    ⟨Fin.zero_le _,Fin.le_last _,Fin.zero_le _,Fin.le_last _⟩,right_zero]
  simp only [B,bitPair,duo,Matrix.cons_val_zero,Matrix.smul_apply,smul_eq_mul]
  ring

theorem t_one : T P l 1 = layers (1/16) ((1/4 : ℝ) • P.A 1) l 0 := by
  ext i j
  rw [T,normalizedBlock,Matrix.of_apply,ite_eq_left
    ⟨Fin.zero_le _,Fin.le_last _,Fin.zero_le _,Fin.le_last _⟩,right_one]
  simp [B,bitPair,duo]

end Binary
end FeedbackProof
end
