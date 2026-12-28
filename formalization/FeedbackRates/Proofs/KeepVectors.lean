module

public import FeedbackRates.Proofs.Retained

/-!
# Passage between the padded and retained actions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

def supported (a b : Fin d) (x : Vec d) := ∀ i, ¬ (a ≤ i ∧ i ≤ b) → x i = 0

theorem outside_col (a b j : Fin d) (P : Mat d) (g : ¬ (a ≤ j ∧ j ≤ b)) (x : Vec d) :
    Matrix.vecMul x (keep a b P) j = x j * P j j := by
  rw [Matrix.vecMul,dotProduct,Finset.sum_eq_single j]
  · rw [keep_diag]
  · intro i _ h
    simp [keep,mask,h,g]
  simp

theorem outside_row (a b i : Fin d) (P : Mat d) (g : ¬ (a ≤ i ∧ i ≤ b)) (x : Vec d) :
    (keep a b P).mulVec x i = P i i * x i := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single i]
  · rw [keep_diag]
  · intro j _ h
    simp only [keep,mask,Matrix.of_apply]
    rw [ite_eq_right (by grind),zero_mul]
  simp

theorem inside_row (s : supported a b x) (h : upper A) (w : Word 2) :
    Matrix.vecMul x (prod (normalizedBlock A a b) w) = Matrix.vecMul x (D A a b w) := by
  by_cases nw : w = []
  · simp [nw]
  rw [padded h _ _ nw]
  ext j
  simp only [Matrix.vecMul,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases t : a ≤ i ∧ i ≤ b
  · simp only [D,keep,mask,Matrix.of_apply]
    split_ifs <;> grind
  simp [s i t]

theorem inside_col (s : supported a b x) (h : upper A) (w : Word 2) :
    (prod (normalizedBlock A a b) w).mulVec x = (D A a b w).mulVec x := by
  by_cases nw : w = []
  · simp [nw]
  rw [padded h _ _ nw]
  ext i
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases t : a ≤ j ∧ j ≤ b
  · simp only [D,keep,mask,Matrix.of_apply]
    split_ifs <;> grind
  simp [s j t]

theorem col_a (h : upper A) (a b : Fin d) (w : Word 2) :
    (D A a b w).mulVec (axis a) = ratio A a b w • axis a := by
  rw [axis,Matrix.mulVec_single_one]
  ext i
  change D A a b w i a = _
  by_cases e : i = a
  · simp [e]
  rw [Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero]
  rcases lt_or_gt_of_ne e with lt|gt
  · simp [D,keep,mask,lt.not_ge,e]
  exact D_upper h a b w gt

theorem row_b (r : regular A) (h : upper A) (a b : Fin d) (w : Word 2) :
    Matrix.vecMul (axis b) (D A a b w) = axis b := by
  rw [axis,Matrix.single_one_vecMul]
  ext i
  change D A a b w b i = _
  by_cases e : i = b
  · subst i
    rw [last r h,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne e]
  rcases lt_or_gt_of_ne e with lt|gt
  · exact D_upper h a b w lt
  simp [D,keep,mask,gt.not_ge,gt.ne]

theorem coordinate (r : regular A) (h : upper A) (a b : Fin d) (w : Word 2) (x : Vec d) :
    (D A a b w).mulVec x b = x b := by
  rw [← axis_coord b ((D A a b w).mulVec x),Matrix.dotProduct_mulVec,row_b r h,axis_coord]

theorem top (h : upper A) (ab : a < b) (w : Word 2) :
    prod (normalizedBlock A a b) w a a = ratio A a b w := by
  by_cases nw : w = []
  · simp [nw,ratio]
  rw [padded h _ _ nw]
  simp [mask,ab.le,frac_val,ratio]

theorem left_support (h : upper A) (nw : w ≠ []) (p : t ≠ 0)
    (e : Matrix.vecMul x (prod (normalizedBlock A a b) w) = t • x) :
    supported a b x := by
  rw [padded h _ _ nw] at e
  intro j g
  apply (mul_eq_zero.mp (show t * x j = 0 from ?_)).resolve_left p
  rw [← smul_eq_mul,← Pi.smul_apply,← e,Matrix.vecMul,dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  simp [mask,g]

theorem right_support (h : upper A) (nw : w ≠ [])
    (e : (prod (normalizedBlock A a b) w).mulVec x = x) :
    supported a b x := by
  rw [padded h _ _ nw] at e
  intro i g
  rw [← e,Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  simp only [mask,Matrix.of_apply]
  rw [ite_eq_right (by grind),zero_mul]

end Couple
end FeedbackProof
end
