module

public import FeedbackRates.Proofs.BinaryRate

/-!
# Observation recurrences for the normalized upper right entry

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

def col := (prod (T P l) w).mulVec (axis (last d))
def middle := fun i : Fin d => col P l w (mid i)
def S := prod (T P l) w 0 (last d)
def H := dotProduct l ((prod P.A u).mulVec (middle P l w))
def f := dotProduct l (P.state w)

theorem S_col : S P l w = col P l w 0 := by
  rw [S,col,Matrix.mulVec,dotProduct_comm,axis_coord]

theorem col_step (i : Fin 2) :
    col P l (w ++ [i]) = (T P l i).mulVec (col P l w) := by
  rw [col,prod_act,prod_cons,prod_nil,Matrix.one_mul,col]

@[simp] theorem col_end : col P l w (last d) = 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [col,axis]
  | append_singleton w i h =>
    rw [col_step]
    fin_cases i <;> simp [t_zero,t_one,Matrix.mulVec,layers_dot,h]

@[simp] theorem S_nil : S P l [] = 0 := by
  rw [S_col]
  simp [col,axis,Ne.symm end_ne]

@[simp] theorem H_nil : H P l [] u = 0 := by
  have e : middle P l [] = 0 := by
    funext i
    simp [middle,col,axis]
  simp [H,e]

@[simp] theorem S_zero : S P l (w ++ [0]) = 16 * S P l w := by
  simp only [S_col,col_step,t_zero,Matrix.mulVec,layers_top,layers_dot]
  simp

@[simp] theorem S_one : S P l (w ++ [1]) = S P l w / 16 + H P l w [] := by
  simp [S_col,col_step,t_one,Matrix.mulVec,layers_dot,H]
  unfold middle
  ring

theorem mid_zero : middle P l (w ++ [0]) =
    (2:ℝ) • (P.A 0).mulVec (middle P l w) + P.v := by
  funext i
  simp [middle,col_step,t_zero,Matrix.mulVec,layers_dot]
  exact smul_dotProduct (2:ℝ) (P.A 0 i) (middle P l w)

theorem mid_one : middle P l (w ++ [1]) =
    (1/4:ℝ) • (P.A 1).mulVec (middle P l w) := by
  funext i
  simp [middle,col_step,t_one,Matrix.mulVec,layers_dot]
  exact smul_dotProduct ((4:ℝ)⁻¹) (P.A 1 i) (middle P l w)

@[simp] theorem H_zero : H P l (w ++ [0]) u = 2 * H P l w (0::u) + f P l u := by
  simp [H,f,Counter.state,mid_zero,Matrix.mulVec_add,Matrix.mulVec_smul,
    dotProduct_add,dotProduct_smul,Matrix.mulVec_mulVec,prod_cons]

@[simp] theorem H_one : H P l (w ++ [1]) u = H P l w (1::u) / 4 := by
  simp [H,mid_one,Matrix.mulVec_smul,dotProduct_smul,Matrix.mulVec_mulVec,prod_cons]
  ring


theorem mono (h : ∀ u, 0 ≤ f P l u) : 0 ≤ S P l w ∧ ∀ u, 0 ≤ H P l w u := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    obtain ⟨p,q⟩ := ih
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · simp only [S_zero,H_zero]
      exact ⟨by positivity,fun u => add_nonneg (mul_nonneg (by norm_num) (q _)) (h _)⟩
    change 0 ≤ S P l (w ++ [1]) ∧ _
    rw [S_one]
    refine ⟨add_nonneg (by positivity) (q _),fun u => ?_⟩
    rw [H_one]
    exact div_nonneg (q _) (by norm_num)

@[simp] theorem weight_zero : midWeight (w ++ [0]) = 2 * midWeight w := by
  simp [midWeight,List.count_append,pow_add]
  ring

@[simp] theorem weight_one : midWeight (w ++ [1]) = midWeight w / 4 := by
  simp [midWeight,List.count_append,pow_add]
  ring

def invariant := ∀ (w : Word 2) (n j : ℕ), f P l (pad n w j) = f P l w

theorem H_start (h : invariant P l) (n : ℕ) :
    H P l (List.replicate n 0) u = (2^n - 1) * f P l u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have e : f P l (0 :: u) = f P l u := by simpa [pad] using h u 1 0
    rw [List.replicate_succ',H_zero,ih,e,pow_succ]
    ring

theorem H_prefix (h : invariant P l) (n : ℕ) :
    H P l (List.replicate n 0 ++ w) u =
      (2^n - 1) * midWeight w * f P l (w ++ u) + H P l w u := by
  induction w using List.reverseRecOn generalizing u with
  | nil => simp [H_start P l u h,midWeight]
  | append_singleton w i ih =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [← List.append_assoc,H_zero,ih,H_zero,weight_zero,List.append_assoc,List.singleton_append]
      ring
    rw [← List.append_assoc,H_one,ih,H_one,weight_one,List.append_assoc,List.singleton_append]
    ring

theorem S_prefix (h : invariant P l) :
    ∃ a : ℝ, ∀ n : ℕ, S P l (List.replicate n 0 ++ w) = (2^n - 1) * a + S P l w := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0,fun n => ?_⟩
    simp only [List.append_nil,mul_zero,zero_add,S_nil]
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ',S_zero,ih,mul_zero]
  | append_singleton w i ih =>
    obtain ⟨a,e⟩ := ih
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · refine ⟨16*a,fun n => ?_⟩
      rw [← List.append_assoc,S_zero,e,S_zero]
      ring
    refine ⟨a/16+midWeight w*f P l w,fun n => ?_⟩
    rw [← List.append_assoc,S_one,e,S_one,H_prefix P l w [] h,List.append_nil]
    ring


theorem H_trail (h : invariant P l) :
    H P l w (u ++ [1]) = H P l w u := by
  induction w using List.reverseRecOn generalizing u with
  | nil => simp
  | append_singleton w i ih =>
    have e : f P l (u ++ [1]) = f P l u := by simpa [pad] using h u 0 1
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [H_zero,← List.cons_append,ih,e,H_zero]
    rw [H_one,← List.cons_append,ih,H_one]

theorem H_suffix (h : invariant P l) (n : ℕ) :
    H P l (w ++ List.replicate n 1) [] = (1/4)^n * H P l w [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ',← List.append_assoc,H_one,
      show ([1]: Word 2) = [] ++ [1] from rfl,H_trail _ _ _ _ h,ih,pow_succ]
    ring

theorem S_suffix (h : invariant P l) (n : ℕ) :
    S P l (w ++ List.replicate n 1) =
      (1/4)^n * ((1/4)^n * S P l w + 16/3 * (1-(1/4)^n) * H P l w []) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ',← List.append_assoc,S_one,ih,H_suffix _ _ _ h,pow_succ]
    ring

end Binary
end FeedbackProof
end
