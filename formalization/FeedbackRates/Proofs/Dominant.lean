module

public import FeedbackRates.Proofs.KeepVectors

/-!
# Normalized powers at the two dominant words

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

theorem ratio_ne (r : regular A) (h : upper A) (a b : Fin d) (w : Word 2) :
    ratio A a b w ≠ 0 :=
  div_ne_zero (abs_pos.mp (diag_pos r h _ _)) (abs_pos.mp (diag_pos r h _ _))

theorem scale_pos [NeZero d] (r : regular A) (h : upper A) (b : Fin d) (w : Word 2) :
    0 < factor A b w := div_pos (diag_pos r h _ _) (pow_pos (Plane.regular_L r) _)

theorem small (r : regular A) (h : upper A) (m : dominant A a b w) (na : j ≠ a) (nb : j ≠ b) :
    |D A a b w j j| < |ratio A a b w| ∧ |D A a b w j j| < 1 := by
  rw [diag,ratio,abs_div,abs_div,div_lt_div_iff_of_pos_right (diag_pos r h w b),
    div_lt_one (diag_pos r h w b)]
  exact lt_min_iff.mp (m _ na nb)

def lead (A : Family 2 d) (a b : Fin d) (X : Word 2) :=
  (ratio A a b X)⁻¹ • D A a b X

theorem lead_col (r : regular A) (h : upper A) (a b : Fin d) (X : Word 2) :
    (lead A a b X).mulVec (axis a) = axis a := by
  rw [lead,Matrix.smul_mulVec,col_a h,inv_smul_smul₀ (ratio_ne r h _ _ _)]

theorem lead_diag (r : regular A) (h : upper A) (m : dominant A a b X)
    (p : 1 < ratio A a b X) (j : Fin d) (ne : j ≠ a) : |lead A a b X j j| < 1 := by
  rw [lead,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_inv,inv_mul_lt_iff₀
    (abs_pos.mpr (ratio_ne r h _ _ _)),mul_one]
  by_cases e : j = b
  · rw [e,last r h,abs_one]
    exact p.trans_le (le_abs_self _)
  exact (small r h m ne e).1

theorem tail_diag (r : regular A) (h : upper A) (m : dominant A a b Y)
    (p : 0 < ratio A a b Y) (q : ratio A a b Y < 1) (j : Fin d) (ne : j ≠ b) :
    |D A a b Y j j| < 1 := by
  by_cases e : j = a
  · rw [e,first,abs_of_pos p]
    exact q
  exact (small r h m e ne).2

structure Data (A : Family 2 d) (a b : Fin d) (X Y : Word 2) (l x : Vec d) : Prop where
  reg : regular A
  tri : upper A
  lt : a < b
  dx : dominant A a b X
  dy : dominant A a b Y
  high : 1 < ratio A a b X
  pos : 0 < ratio A a b Y
  low : ratio A a b Y < 1
  left : Matrix.vecMul l (lead A a b X) = l
  la : l a = 1
  right : (D A a b Y).mulVec x = x
  xb : x b = 1
  ls : supported a b l
  xs : supported a b x

theorem given (r : regular A) (h : upper A) (ab : a < b) (s : signData A a b X Y l x) :
    Data A a b X Y l x := by
  obtain ⟨dx,dy,hx,py,hy,e,la,g,xb⟩ := s
  have nw : X ≠ [] := by intro n; simp [n] at hx
  have nv : Y ≠ [] := by intro n; simp [n] at hy
  have ls := left_support h nw (zero_lt_one.trans hx).ne' e
  have xs := right_support h nv g
  rw [top h ab] at hx py hy
  rw [top h ab,inside_row ls h] at e
  rw [inside_col xs h] at g
  refine ⟨r,h,ab,dx,dy,hx,py,hy,?_,la,g,xb,ls,xs⟩
  rw [lead,Matrix.vecMul_smul,e,inv_smul_smul₀ (ratio_ne r h _ _ _)]

theorem make (r : regular A) (h : upper A) (ab : a < b)
    (dx : dominant A a b X) (dy : dominant A a b Y)
    (hx : 1 < ratio A a b X) (py : 0 < ratio A a b Y) (hy : ratio A a b Y < 1) :
    ∃ l x, signData A a b X Y l x := by
  obtain ⟨l,e,la⟩ := left_eigen (scalar_upper _ (D_upper h _ _ _))
    (lead_diag r h dx hx) (lead_col r h _ _ _)
  obtain ⟨x,g,xb⟩ := right_eigen (D_upper h _ _ _) (tail_diag r h dy py hy) (row_b r h _ _ _)
  have ml : Matrix.vecMul l (D A a b X) = ratio A a b X • l := by
    conv => rhs; rw [← e,Matrix.vecMul_smul,smul_inv_smul₀ (ratio_ne r h _ _ _)]
  have ls : supported a b l := by
    intro j n
    have ja : j ≠ a := by grind
    have jb : j ≠ b := by grind
    have z := congrFun ml j
    rw [D,outside_col _ _ _ _ n,Pi.smul_apply,smul_eq_mul,← keep_diag a b (fraction (prod A X) b) j] at z
    by_contra ne
    have u : D A a b X j j = ratio A a b X := mul_left_cancel₀ ne (z.trans (mul_comm _ _))
    exact (small r h dx ja jb).1.ne (congrArg abs u)
  have xs : supported a b x := by
    intro j n
    have ja : j ≠ a := by grind
    have jb : j ≠ b := by grind
    have z := congrFun g j
    rw [D,outside_row _ _ _ _ n,← keep_diag a b (fraction (prod A Y) b) j] at z
    by_contra ne
    have u : D A a b Y j j = 1 := mul_right_cancel₀ ne (z.trans (one_mul _).symm)
    exact (small r h dy ja jb).2.ne ((congrArg abs u).trans abs_one)
  refine ⟨l,x,dx,dy,?_,?_,?_,?_,la,?_,xb⟩
  · rwa [top h ab]
  · rwa [top h ab]
  · rwa [top h ab]
  · rwa [inside_row ls h,top h ab]
  rwa [inside_col xs h]

end Couple
end FeedbackProof
end
