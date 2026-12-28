module

public import FeedbackRates.Proofs.Elliptic

/-!
# Exact tests for strict and weak quadratic inequalities in two dimensions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Rot
variable {P Q G T : Mat 2} {x y : Vec 2} {B : Family 2 2} {t u : ℝ}

def form (P : Mat 2) (x : Vec 2) := dotProduct x (P.mulVec x)

theorem expand_form (h : P 1 0 = P 0 1) (x : Vec 2) :
    form P x = P 0 0 * x 0 ^ 2 + 2*P 0 1 * x 0 * x 1 + P 1 1 * x 1 ^ 2 := by
  simp [form,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h]
  ring

theorem completing (h : P 1 0 = P 0 1) (x : Vec 2) :
    P 0 0 * form P x = (P 0 0 * x 0 + P 0 1 * x 1)^2 + P.det * x 1^2 := by
  rw [expand_form h,Matrix.det_fin_two,h]
  ring

theorem diagonal_form (P : Mat 2) (i : Fin 2) : form P (axis i) = P i i := by
  simp [form,axis]

theorem zero_corner (h : P 1 0 = P 0 1) (z : P 0 0 = 0)
    (p : ∀ x, 0 ≤ form P x) : P 0 1 = 0 := by
  by_contra n
  have u := p ![-(P 1 1 + 1)/(2*P 0 1),1]
  rw [expand_form h] at u
  have e : 2 * P 0 1 * (-(P 1 1 + 1)/(2*P 0 1)) = -(P 1 1 + 1) := by field_simp
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,z,zero_mul,e] at u
  linarith

theorem semidefinite (h : P 1 0 = P 0 1) :
    (∀ x, 0 ≤ form P x) ↔ 0 ≤ P 0 0 ∧ 0 ≤ P 1 1 ∧ 0 ≤ P.det := by
  constructor
  · intro u
    have d (i) : 0 ≤ P i i := by rw [← diagonal_form P i]; apply u
    refine ⟨d _,d _,?_⟩
    rcases (d 0).eq_or_lt with z|p
    · rw [Matrix.det_fin_two,h,zero_corner h z.symm u,← z]
      norm_num
    have b := mul_nonneg p.le (u ![-P 0 1, P 0 0])
    rw [completing h] at b
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_neg,mul_comm (P 0 0) (P 0 1),
      neg_add_cancel,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at b
    exact nonneg_of_mul_nonneg_left b (sq_pos_of_pos p)
  rintro ⟨a,c,d⟩ x
  rcases a.eq_or_lt with e|p
  · have z : P 0 1 = 0 := by
      rw [Matrix.det_fin_two,h,← e] at d
      nlinarith
    rw [expand_form h,z,← e]
    simpa using mul_nonneg c (sq_nonneg (x 1))
  apply nonneg_of_mul_nonneg_right _ p
  rw [completing h]
  exact add_nonneg (sq_nonneg _) (mul_nonneg d (sq_nonneg _))

theorem definite (h : P 1 0 = P 0 1) :
    (∀ x, x ≠ 0 → 0 < form P x) ↔ 0 < P 0 0 ∧ 0 < P.det := by
  constructor
  · intro u
    have a : 0 < P 0 0 := by rw [← diagonal_form P 0]; exact u _ (axis_ne _)
    have n : ![-P 0 1,P 0 0] ≠ (0 : Vec 2) :=
      fun z => a.ne' (congrFun z 1)
    have b := mul_pos a (u _ n)
    rw [completing h] at b
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_neg,mul_comm (P 0 0) (P 0 1),
      neg_add_cancel,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at b
    exact ⟨a,pos_of_mul_pos_left b (sq_nonneg _)⟩
  rintro ⟨a,d⟩ x n
  simpa [form] using (positive h a d).dotProduct_mulVec_pos n


theorem norm_metric (g : G.PosDef) : IsNorm (metricNorm G) := by
  obtain ⟨T,h,e⟩ := frame g
  have eq : metricNorm G = fun x => eucl (T.mulVec x) := by
    funext x
    rw [metricNorm,e,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    simp only [dotProduct,sq,eucl]
  rw [eq]
  exact pull_norm eucl_norm (Matrix.mulVec_injective_of_isUnit (T.isUnit_iff_isUnit_det.mpr h))

theorem metric_sq (g : G.PosDef) (x : Vec 2) : metricNorm G x ^ 2 = form G x := by
  apply Real.sq_sqrt
  by_cases h : x = 0
  · simp [h]
  simpa using (g.dotProduct_mulVec_pos h).le

def excess (G P : Mat 2) (u : ℝ) := u • G - P.transpose * G * P

theorem symmetric (g : G.PosDef) (P : Mat 2) (u : ℝ) :
    excess G P u 1 0 = excess G P u 0 1 := by
  have e : G.transpose = G := by simpa using g.1.eq
  have b : (excess G P u).transpose = excess G P u := by
    simp only [excess,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_mul,e,
      Matrix.transpose_transpose,Matrix.mul_assoc]
  exact congrArg (fun M : Mat 2 => M 0 1) b

theorem excess_form (g : G.PosDef) (P : Mat 2) (u : ℝ) (x : Vec 2) :
    form (excess G P u) x = u * (metricNorm G x)^2 - (metricNorm G (P.mulVec x))^2 := by
  rw [metric_sq g,metric_sq g,form,excess,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_smul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ (P.transpose),Matrix.vecMul_transpose]
  rfl


def PD (Q : Mat 2) := 0 < Q 0 0 ∧ 0 < Q.det
def PSD (Q : Mat 2) := 0 ≤ Q 0 0 ∧ 0 ≤ Q 1 1 ∧ 0 ≤ Q.det

theorem square_strict (g : G.PosDef) (P : Mat 2) (u : ℝ) :
    op (metricNorm G) P ^ 2 < u ↔ PD (excess G P u) := by
  rw [PD,← definite (symmetric g P u)]
  have h := norm_metric g
  constructor
  · intro b x hx
    rw [excess_form g,sub_pos]
    exact ((sq_le_sq₀ (h.nn _) (mul_nonneg (h.op_nn _) (h.nn _))).mpr
      (h.apply_le P x)).trans_lt (by rw [mul_pow]; gcongr; exact sq_pos_of_pos (h.pos hx))
  intro b
  obtain ⟨x,hx,e⟩ := (h.op_max P).1
  have z := b x (h.unit_ne hx)
  rwa [excess_form g,hx,one_pow,mul_one,← e,sub_pos] at z

theorem square_weak (g : G.PosDef) (P : Mat 2) (u : ℝ) :
    op (metricNorm G) P ^ 2 ≤ u ↔ PSD (excess G P u) := by
  rw [PSD,← semidefinite (symmetric g P u)]
  have h := norm_metric g
  constructor
  · intro b x
    rw [excess_form g,sub_nonneg]
    exact ((sq_le_sq₀ (h.nn _) (mul_nonneg (h.op_nn _) (h.nn _))).mpr
      (h.apply_le P x)).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right b (sq_nonneg _))
  intro b
  obtain ⟨x,hx,e⟩ := (h.op_max P).1
  have z := b x
  rwa [excess_form g,hx,one_pow,mul_one,← e,sub_nonneg] at z

def stretch (G : Mat 2) (B : Family 2 2) := op (metricNorm G) (normal B 1)

theorem stretch_square (g : G.PosDef) (h : regular B) :
    stretch G B ^ 2 = op (metricNorm G) (B 1) ^ 2 / |(B 1).det| := by
  rw [stretch,normal,scale,(norm_metric g).op_smul,abs_of_pos (Real.exp_pos _),mul_pow,
    Plane.cost_factor _ _ (h 1),div_eq_mul_inv,mul_comm]

theorem stretch_pos (g : G.PosDef) (h : regular B) : 0 < stretch G B := by
  have i := Matrix.mulVec_injective_of_isUnit ((normal B 1).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (unimod_regular (Plane.normal_unit h) 1)))
  obtain ⟨x,hx,e⟩ := ((norm_metric g).op_max (normal B 1)).1
  rw [stretch,e]
  exact (norm_metric g).pos fun z =>
    (norm_metric g).unit_ne hx (i (z.trans (Matrix.mulVec_zero _).symm))

theorem stretch_lower (g : G.PosDef) (h : regular B) (r : ℝ) :
    r < stretch G B ↔ r < 0 ∨ ¬PSD (excess G (B 1) (r^2 * |(B 1).det|)) := by
  by_cases z : r < 0
  · exact iff_of_true (z.trans (stretch_pos g h)) (Or.inl z)
  rw [or_iff_right z,← square_weak g,not_le,← sq_lt_sq₀ (le_of_not_gt z) (stretch_pos g h).le,
    stretch_square g h,lt_div_iff₀ (abs_pos.mpr (h 1))]

theorem stretch_upper (g : G.PosDef) (h : regular B) (r : ℝ) :
    stretch G B < r ↔ 0 < r ∧ PD (excess G (B 1) (r^2 * |(B 1).det|)) := by
  by_cases z : 0 < r
  · rw [and_iff_right z,← square_strict g,← sq_lt_sq₀ (stretch_pos g h).le z.le,
      stretch_square g h,div_lt_iff₀ (abs_pos.mpr (h 1))]
  exact iff_of_false (fun lt => z ((stretch_pos g h).trans lt)) (fun b => z b.1)

end Rot
end FeedbackProof
end
