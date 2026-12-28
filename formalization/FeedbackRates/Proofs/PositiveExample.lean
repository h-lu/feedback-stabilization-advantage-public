module

public import FeedbackRates.Proofs.TriExample

/-!
# Equal rates on each consecutive two-dimensional block

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace PositiveExample
open Real (log)
open Tri

theorem block_data (j : Fin 3) (hj : j.val < 2) :
    regular (block j) ∧ upper (block j) := by
  let f (k : Fin 2) := j + k.castSucc
  have t : StrictMono f := by
    intro x y p
    simp only [f,Fin.lt_def,Fin.val_add,Fin.val_castSucc]
    omega
  have h : upper (block j) := fun i x y l => positive.1 i _ _ (t l)
  exact ⟨regular_diag h (fun i l => (positive.2.2 i (f l)).ne'),h⟩

theorem left : optimum (block 0) 1 := by
  refine endpoint (a := 0) ⟨zero_le_one,le_rfl⟩ ?_ ?_
  · intro i
    fin_cases i
    · exact le_rfl
    change line (block 0) 1 1 ≤ line (block 0) 0 1
    rw [line_one,line_one]
    exact Real.log_le_log (by change 0 < |(1:ℝ)/4|; norm_num)
      (by change |(1:ℝ)/4| ≤ |(1:ℝ)/2|; norm_num)
  have h : line (block 0) 0 1 < line (block 0) 0 0 := by
    rw [line_one,line_zero]
    change log |(1:ℝ)/2| < log |(2:ℝ)|
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact fun _ m => (decreasing h).antitone m.2

theorem right : optimum (block 1) 0 := by
  refine endpoint (a := 1) ⟨le_rfl,zero_le_one⟩ ?_ ?_
  · intro i
    fin_cases i
    · change line (block 1) 0 0 ≤ line (block 1) 1 0
      rw [line_zero,line_zero]
      exact Real.log_le_log (by change 0 < |(1:ℝ)/4|; norm_num)
        (by change |(1:ℝ)/4| ≤ |(1:ℝ)/2|; norm_num)
    exact le_rfl
  have h : line (block 1) 1 0 < line (block 1) 1 1 := by
    rw [line_zero,line_one]
    change log |(1:ℝ)/2| < log |(2:ℝ)|
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact fun _ m => (increasing h).monotone m.1

theorem full_gain : F A < 1 := by
  have g := ((prove_coupling _ _ _ _ critical_pair.1).2 _ _ _ _ data).1.mpr signs_both
  rwa [critical_pair.2.2] at g

end PositiveExample

open PositiveExample

theorem prove_positiveExample :
  let A := duo !![2,0,0; 0,1/4,1/2; 0,0,1/2] !![1/2,-8,3/2; 0,1/4,0; 0,0,2]
  let l : Vec 3 := ![1,0,0]
  let v : Vec 3 := ![1,0,1]
  let T := normalizedBlock A 0 2
  let block (j : Fin 3) : Family 2 2 := fun i => (A i).submatrix
    (fun t : Fin 2 => j + t.castSucc) (fun t : Fin 2 => j + t.castSucc)
  positiveTri A ∧ critical A 0 2 ∧ optimum A (1/2) ∧ L A = 1 ∧
  signData A 0 2 [0] [1] l v ∧ dotProduct l v = 1 ∧
  dotProduct l ((prod T []).mulVec v) = 1 ∧
  dotProduct l ((prod T [0,1]).mulVec v) = -9/4 ∧
  bothSigns (signs A 0 2 l v) ∧ F A < 1 ∧
  optimum (block 0) 1 ∧ optimum (block 1) 0 ∧
  ∀ j : Fin 3, j.val < 2 → F (block j) = L (block j) := by
  intro A l v T block
  refine ⟨positive,critical_pair.1,critical_pair.2.1,critical_pair.2.2,data,pos_pair,
    by rw [prod_nil,Matrix.one_mulVec]; exact pos_pair,neg_pair,signs_both,full_gain,left,right,?_⟩
  intro j h
  obtain ⟨r,t⟩ := block_data j h
  apply Tri.equality r t
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact Or.inr (Or.inl left)
  exact Or.inl right

end FeedbackProof
end
