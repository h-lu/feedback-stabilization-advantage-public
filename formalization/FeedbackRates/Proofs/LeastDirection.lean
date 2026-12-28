module

public import FeedbackRates.Proofs.Orbit

/-!
# Least expansion and the strict Euclidean threshold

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

theorem least (P : Mat 2) (x : Vec 2) :
    second P * eucl x ≤ eucl (P.mulVec x) := by
  apply le_of_sq_le_sq _ (eucl_norm.nn _)
  rw [svCoord_sq,mul_pow,← svCoord_norm P x,eucl_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (second_nn P)
    ((eucMap P).singularValues_antitone (show i.val ≤ 1 by omega)) 2) (sq_nonneg _)

theorem attained (P : Mat 2) :
    ∃ y : Vec 2, eucl y = 1 ∧ eucl (P.mulVec y) = second P := by
  let y := (svCoord P).symm (axis 1)
  have e : svCoord P y = axis 1 := (svCoord P).apply_symm_apply _
  have hy : eucl y = 1 := by rw [← svCoord_norm P y,e,eucl_axis]
  refine ⟨y,hy,le_antisymm ?_ (by simpa only [hy,mul_one] using least P y)⟩
  have r : eucl (P.mulVec y) ≤ second P * eucl y := by
    apply svCoord_upper _ _ (second_nn P)
    intro i hi
    fin_cases i
    · simp [e,axis] at hi
    exact le_rfl
  rwa [hy,mul_one] at r

theorem isometry (ort : P.transpose * P = 1) (det : P.det = 1) (x : Vec 2) :
    eucl (P.mulVec x) = eucl x := by
  obtain ⟨z,rfl⟩ := of_orthogonal ort det
  rw [← coord_norm,coord_mul,norm_mul,Circle.norm_coe,one_mul,coord_norm]

theorem gain_iff (ort : P.transpose * P = 1) (det : P.det = 1)
    (h : ∀ n : ℕ, 0 < n → P^n ≠ 1) (Q : Mat 2) :
    F (duo P Q) < 1 ↔ second Q < 1 := by
  rw [F_iff eucl_norm zero_lt_one]
  constructor
  · intro f
    by_contra! lb
    have all (w : Word 2) (x : Vec 2) :
        eucl x ≤ eucl ((prod (duo P Q) w).mulVec x) := by
      induction w generalizing x with
      | nil => simp
      | cons i w ih =>
        rw [prod_cons,← Matrix.mulVec_mulVec]
        apply le_trans _ (ih _)
        fin_cases i
        · exact (isometry ort det x).ge
        exact le_trans (le_mul_of_one_le_left (eucl_norm.nn x) lb) (least Q x)
    obtain ⟨w,_,b⟩ := f (axis 0) (eucl_axis 0)
    rw [one_pow] at b
    exact ((eucl_axis 0).symm.le.trans (all w _)).not_gt b
  · intro b x hx
    obtain ⟨y,hy,ey⟩ := attained Q
    have nh : {v | eucl (Q.mulVec v) < 1} ∈ 𝓝 y :=
      (isOpen_lt (eucl_norm.continuous.comp (continuous_const.matrix_mulVec continuous_id))
        continuous_const).mem_nhds (show eucl (Q.mulVec y) < 1 by rwa [ey])
    obtain ⟨n,hn⟩ := orbit ort det h hx hy nh
    refine ⟨repeatWord [0] n ++ [1],by simp,?_⟩
    simp only [one_pow,prod_append,prod_repeat,prod_cons,prod_nil,Matrix.one_mul,
      ← Matrix.mulVec_mulVec]
    exact hn

theorem threshold (g : unimod B) (ort : (B 0).transpose * B 0 = 1)
    (det : (B 0).det = 1) (h : ∀ n : ℕ, 0 < n → (B 0)^n ≠ 1) (hu : 0 ≤ u) :
    let A := duo (B 0) (Real.exp u • B 1)
    L A = 1 ∧ (F A < L A ↔ u < Real.log (op eucl (B 1))) := by
  intro A
  have p := Real.exp_pos u
  have l : L A = 1 := by
    apply le_antisymm
    · have b := L_pow A eucl_norm [0]
      simp only [List.length_singleton,pow_one,prod_cons,prod_nil,Matrix.one_mul] at b
      apply b.trans
      exact eucl_norm.op_le (B 0) fun x => (isometry ort det x).le.trans (one_mul _).symm.le
    have lb : L B ≤ 1 * L A := by
      refine (factor_bound zero_lt_one ?_).2
      intro i
      fin_cases i
      · exact ⟨1,by simp,by simp [A,duo]⟩
      refine ⟨(Real.exp u)⁻¹,?_,?_⟩
      · rw [abs_inv, abs_of_pos p]
        exact inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr hu)
      simp [A,duo,inv_smul_smul₀ p.ne']
    simpa only [one_mul] using (unimod_L g).trans lb
  refine ⟨l,?_⟩
  have e := g 1
  rw [planar_det] at e
  have b : 0 < op eucl (B 1) := (eucl_norm.op_nn _).lt_of_ne fun z => by
    rw [← z,zero_mul] at e
    exact zero_ne_one e
  rw [l,gain_iff ort det h,Real.lt_log_iff_exp_lt b]
  have s : second (Real.exp u • B 1) = Real.exp u * second (B 1) := by
    apply mul_left_cancel₀ (mul_pos p b).ne'
    calc
      _ = |(Real.exp u • B 1).det| := by
        rw [planar_det,eucl_norm.op_smul,abs_of_pos p]
      _ = _ := by
        rw [Matrix.det_smul, Fintype.card_fin, abs_mul,abs_pow,abs_of_pos p,g]
        linear_combination -(Real.exp u)^2 * e
  rw [s,← mul_lt_mul_iff_left₀ b]
  constructor <;> intro a <;> linarith [congrArg (Real.exp u * ·) e]

end Rot
end FeedbackProof
end
