module

public import FeedbackRates.Proofs.PivotLimits

/-!
# Retaining a contiguous principal block and the exterior diagonal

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

def mask (a b : Fin d) (diag : Bool) (P : Mat d) : Mat d := Matrix.of fun i j =>
  if (a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b) ∨ (diag ∧ i=j) then P i j else 0

abbrev keep (a b : Fin d) (P : Mat d) := mask a b true P

theorem mask_upper (a b : Fin d) (diag : Bool) (h : P.IsUpperTriangular) :
    (mask a b diag P).IsUpperTriangular := by
  intro i j u
  simp [mask,h u]

theorem mask_mul (a b : Fin d) (diag : Bool) (h : P.IsUpperTriangular)
    (g : Q.IsUpperTriangular) :
    mask a b diag (P*Q) = mask a b diag P * mask a b diag Q := by
  ext i j
  simp only [mask,Matrix.of_apply,Matrix.mul_apply]
  conv => lhs; arg 3; rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin d)))]
  rw [← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro k _
  by_cases t : k < i
  · simp [h t]
  by_cases s : j < k
  · simp [g s]
  split_ifs <;> grind

@[simp] theorem keep_one (a b : Fin d) : keep a b 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [keep,mask,h,Matrix.one_apply]

@[simp] theorem keep_diag (a b : Fin d) (P : Mat d) (j : Fin d) : keep a b P j j = P j j :=
  ite_eq_left (Or.inr ⟨rfl,rfl⟩)

theorem mask_smul (a b : Fin d) (diag : Bool) (P : Mat d) (s : ℝ) :
    mask a b diag (s • P) = s • mask a b diag P := by
  ext i j
  simp [mask,mul_ite]

theorem scalar_upper (c : ℝ) (h : P.IsUpperTriangular) : (c • P).IsUpperTriangular := by
  intro i j u
  simp [h u]

def fraction (P : Mat d) (b : Fin d) : Mat d := (P b b)⁻¹ • P

theorem frac_val (P : Mat d) (b i j : Fin d) : fraction P b i j = P i j / P b b := by
  simp [fraction,div_eq_mul_inv,mul_comm]

theorem frac_mul (b : Fin d) (h : P.IsUpperTriangular) (g : Q.IsUpperTriangular) :
    fraction (P*Q) b = fraction P b * fraction Q b := by
  rw [fraction,diagonal_mul h g,fraction,fraction,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_inv]

theorem frac_upper (b : Fin d) (h : P.IsUpperTriangular) : (fraction P b).IsUpperTriangular :=
  scalar_upper _ h

def D (A : Family 2 d) (a b : Fin d) (w : Word 2) := keep a b (fraction (prod A w) b)
def ratio (A : Family 2 d) (a b : Fin d) (w : Word 2) := prod A w a a / prod A w b b
def factor (A : Family 2 d) (b : Fin d) (w : Word 2) := |prod A w b b| / L A ^ w.length

theorem diag (A : Family 2 d) (a b : Fin d) (w : Word 2) (j : Fin d) :
    D A a b w j j = prod A w j j / prod A w b b := by
  rw [D,keep_diag,frac_val]

@[simp] theorem first (A : Family 2 d) (a b : Fin d) (w : Word 2) :
    D A a b w a a = ratio A a b w := diag _ _ _ _ _

@[simp] theorem last (r : regular A) (h : upper A) (a b : Fin d) (w : Word 2) :
    D A a b w b b = 1 := by
  rw [diag,div_self (abs_pos.mp (diag_pos r h _ _))]

@[simp] theorem D_nil (A : Family 2 d) (a b : Fin d) : D A a b [] = 1 := by
  simp [D,fraction]

theorem D_upper (h : upper A) (a b : Fin d) (w : Word 2) : (D A a b w).IsUpperTriangular :=
  mask_upper _ _ _ (frac_upper _ (triangular_prod h _))

theorem append (h : upper A) (a b : Fin d) (w v : Word 2) :
    D A a b (w++v) = D A a b v * D A a b w := by
  simp only [D,keep,prod_append,frac_mul b (triangular_prod h v) (triangular_prod h w),
    mask_mul a b true (frac_upper b (triangular_prod h v)) (frac_upper b (triangular_prod h w))]

theorem ratio_append (h : upper A) (a b : Fin d) (w v : Word 2) :
    ratio A a b (w++v) = ratio A a b v * ratio A a b w := by
  rw [← first,append h,diagonal_mul (D_upper h _ _ _) (D_upper h _ _ _),first,first]

theorem factor_append (h : upper A) (b : Fin d) (w v : Word 2) :
    factor A b (w++v) = factor A b v * factor A b w := by
  simp only [factor,prod_append,diagonal_mul (triangular_prod h v) (triangular_prod h w),
    List.length_append,pow_add,abs_mul,div_mul_div_comm]
  rw [mul_comm (L A ^ v.length)]

theorem padded (h : upper A) (a b : Fin d) (nw : w ≠ []) :
    prod (normalizedBlock A a b) w = mask a b false (fraction (prod A w) b) := by
  have one (i) : normalizedBlock A a b i = mask a b false (fraction (A i) b) := by
    ext j k; simp [normalizedBlock,mask,frac_val]
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases e : w = []
    · simp [e,one]
    rw [prod_cons,prod_cons,ih e,one,frac_mul b (triangular_prod h w) (h i),
      mask_mul _ _ _ (frac_upper _ (triangular_prod h w)) (frac_upper _ (h i))]

end Couple
end FeedbackProof
end
