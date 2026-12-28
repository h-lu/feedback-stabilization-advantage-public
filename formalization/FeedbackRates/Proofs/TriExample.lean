module

public import FeedbackRates.Proofs.Critical

/-!
# An upper triangular example with positive diagonal entries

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

def A := duo !![2,0,0; 0,1/4,1/2; 0,0,1/2] !![1/2,-8,3/2; 0,1/4,0; 0,0,2]
def l : Vec 3 := ![1,0,0]
def v : Vec 3 := ![1,0,1]
def T := normalizedBlock A 0 2
def block (j : Fin 3) : Family 2 2 := fun i => (A i).submatrix
  (fun t : Fin 2 => j + t.castSucc) (fun t : Fin 2 => j + t.castSucc)

theorem positive : positiveTri A := by
  have h : upper A := by
    intro i j k e
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | norm_num at e
  have p : ∀ i j, 0 < A i j j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A,duo]
  exact ⟨h,regular_diag h (fun i j => (p i j).ne'),p⟩

theorem critical_pair : critical A 0 2 ∧ optimum A (1/2) ∧ L A = 1 := by
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  have n := Real.log_neg (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  have u (p) : line A 0 p = (1-p)*log 2 - p*log 2 := by
    norm_num [line,A,duo]; rw [one_div,Real.log_inv]; ring
  have d (p) : line A 2 p = -(1-p)*log 2 + p*log 2 := by
    norm_num [line,A,duo]; rw [one_div,Real.log_inv]; ring
  have z : line A 1 (1/2) = log (1/4) := by
    norm_num [line,A,duo]; ring
  obtain ⟨a,b,e⟩ := recognize positive.2.1 positive.1 (a := 0) (b := 2) (by decide)
    (p := (1:ℝ)/2) (by constructor <;> norm_num) (by rw [u,d]; ring)
    (Or.inl (by rw [u,u,d,d]; constructor <;> linarith)) (by
      intro j k w
      rw [show j = 1 by omega,z,u]
      linarith)
  have q : log (L A) = 0 := by rw [← e,u]; ring
  exact ⟨a,b,by rw [← Real.exp_log (Plane.regular_L positive.2.1),q,Real.exp_zero]⟩

theorem data : signData A 0 2 [0] [1] l v := by
  have a (j : Fin 3) (e : j ≠ 0) (f : j ≠ 2) : j = 1 := by omega
  refine ⟨fun j i h => ?_,fun j i h => ?_,?_,?_,?_,?_,rfl,?_,rfl⟩
  · rw [a j i h]; norm_num [A,duo]
  · rw [a j i h]; norm_num [A,duo]
  · norm_num [normalizedBlock,A,duo]
  · norm_num [normalizedBlock,A,duo]
  · norm_num [normalizedBlock,A,duo]
  · ext i
    fin_cases i <;> norm_num [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,normalizedBlock,A,duo,l]
  · ext i
    fin_cases i <;> norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_three,normalizedBlock,A,duo,v]

theorem pos_pair : dotProduct l v = 1 := by norm_num [l,v,dotProduct,Fin.sum_univ_succ]
theorem neg_pair : dotProduct l ((prod T [0,1]).mulVec v) = -9/4 := by
  norm_num [T,normalizedBlock,A,duo,l,v,dotProduct,Matrix.mulVec,Matrix.mul_apply,Fin.sum_univ_succ]

theorem signs_both : bothSigns (signs A 0 2 l v) :=
  ⟨⟨_,⟨[0,1],rfl⟩,neg_pair.trans_lt (by norm_num)⟩,
   ⟨_,⟨[],rfl⟩,by simp [pos_pair]⟩⟩

end PositiveExample
end FeedbackProof
end
