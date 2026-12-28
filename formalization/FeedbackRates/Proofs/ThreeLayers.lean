module

public import FeedbackRates.Proofs.CountPolynomials
public import FeedbackRates.Proofs.PairingLimits

/-!
# Entries and triangularity of the three-layer sign construction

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

abbrev last (d : ℕ) := Fin.last (d+1)
def mid (j : Fin d) : Fin (d+2) := j.succ.castSucc

theorem layers_ind {C : Fin (d+2) → Prop}
    (start : C 0) (center : ∀ j, C (mid j)) (stop : C (last d)) (i : Fin (d+2)) : C i := by
  induction i using Fin.lastCases with
  | last => exact stop
  | cast i =>
    induction i using Fin.cases with
    | zero => exact start
    | succ j => exact center j

@[simp] theorem lt_top (j : Fin d) : 0 < mid j := by simp [mid,Fin.lt_def]
@[simp] theorem lt_end (j : Fin d) : mid j < last d := Fin.castSucc_lt_last _
@[simp] theorem order : (0 : Fin (d+2)) < last d := by simp [last,Fin.lt_def]
@[simp] theorem m_ne (j : Fin d) : mid j ≠ 0 := (lt_top j).ne'
@[simp] theorem m_last (j : Fin d) : mid j ≠ last d := (lt_end j).ne
@[simp] theorem end_ne : last d ≠ 0 := order.ne'
@[simp] theorem mid_eq (j k : Fin d) : mid j = mid k ↔ j = k := by simp [mid]
@[simp] theorem mid_lt (j k : Fin d) : mid j < mid k ↔ j < k := by simp [mid]

variable (a b : ℝ) (r v : Vec d) (M : Mat d)
@[simp] theorem padded_top : padded a v b 0 = a := by
  unfold padded
  rw [show (0 : Fin (d+2)) = Fin.castAdd 1 (0:Fin (d+1)) from rfl,Fin.append_left]
  simp

@[simp] theorem padded_mid (j : Fin d) : padded a v b (mid j) = v j := by
  unfold padded
  rw [show mid j = Fin.castAdd 1 j.succ from rfl,Fin.append_left]
  simp

@[simp] theorem padded_end : padded a v b (last d) = b := by
  unfold padded
  rw [show last d = Fin.natAdd (d+1) (0:Fin 1) from rfl,Fin.append_right]
  rfl

@[simp] theorem layers_top : layers a M r v 0 = padded a r 0 := by
  funext x
  simp only [layers,Matrix.of_apply]
  rw [show (0 : Fin (d+2)) = Fin.castAdd 1 (0:Fin (d+1)) from rfl,Fin.append_left]
  simp

@[simp] theorem layers_mid (j : Fin d) : layers a M r v (mid j) = padded 0 (M j) (v j) := by
  funext x
  simp only [layers,Matrix.of_apply]
  rw [show mid j = Fin.castAdd 1 j.succ from rfl,Fin.append_left]
  simp

@[simp] theorem layers_end : layers a M r v (last d) = padded 0 (0 : Vec d) 1 := by
  funext x
  simp only [layers,Matrix.of_apply]
  rw [show last d = Fin.natAdd (d+1) (0:Fin 1) from rfl,Fin.append_right]
  rfl


theorem layers_dot (x : Vec (d+2)) :
    dotProduct (padded a v b) x = a * x 0 + dotProduct v (fun i => x (mid i)) + b * x (last d) := by
  rw [dotProduct,Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [show (0:Fin (d+1)).castSucc = 0 from rfl,padded_top,
    show ∀ i : Fin d, padded a v b i.succ.castSucc = v i from padded_mid a b v]
  rw [padded_end]
  rfl

abbrev B := bitPair P.A P.v l

theorem triangular : upper (B P l) := by
  intro i j k h
  induction j using layers_ind <;> induction k using layers_ind <;>
    fin_cases i <;> simp [B,bitPair,duo] at h ⊢
  all_goals first | exact P.tri _ _ _ h | exact ((lt_end _).not_gt h).elim

@[simp] theorem left_zero : B P l 0 0 0 = 4 := by norm_num [B,bitPair,duo]
@[simp] theorem left_one : B P l 1 0 0 = 1/4 := by norm_num [B,bitPair,duo]
@[simp] theorem right_zero : B P l 0 (last d) (last d) = 1/4 := by norm_num [B,bitPair,duo]
@[simp] theorem right_one : B P l 1 (last d) (last d) = 4 := by norm_num [B,bitPair,duo]
@[simp] theorem center_zero (i : Fin d) : B P l 0 (mid i) (mid i) = 1/2 := by
  norm_num [B,bitPair,duo,P.diag]
@[simp] theorem center_one (i : Fin d) : B P l 1 (mid i) (mid i) = 1 := by
  norm_num [B,bitPair,duo,P.diag]

theorem positive : positiveTri (B P l) := by
  have h (i j) : 0 < B P l i j j := by
    fin_cases i <;> induction j using layers_ind <;> norm_num
  refine ⟨triangular P l,fun i => ?_,h⟩
  rw [Matrix.det_of_isUpperTriangular (M := B P l i) (fun j k t => triangular P l i j k t)]
  exact (Finset.prod_pos (fun j _ => h i j)).ne'

theorem injective : Function.Injective (B P l) := by
  intro i j h
  have e := congrArg (fun M : Mat (d+2) => M 0 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at e

end Binary
end FeedbackProof
end
