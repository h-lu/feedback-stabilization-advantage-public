module

public import FeedbackRates.Proofs.Cone
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Right singular coordinates and a one-dimensional projection estimate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Module
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev eucMap (P : Mat d) := Matrix.toEuclideanLin P

theorem dimEuc (d : ℕ) : finrank ℝ (Euc d) = d := by simp [Euc]

theorem eucl_sq (x : Vec d) : eucl x ^ 2 = ∑ j, (x j)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem eucl_axis (i : Fin d) : eucl (axis i) = 1 := by
  simp [eucl, axis, Pi.single_apply]

theorem coord_bound (x : Vec d) (i : Fin d) : |x i| ≤ eucl x := by
  apply le_of_sq_le_sq _ (eucl_norm.nn _)
  rw [sq_abs,eucl_sq]
  exact Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

def rightFrame (P : Mat d) : Euc d ≃ₗᵢ[ℝ] Euc d :=
  ((eucMap P).isSymmetric_adjoint_comp_self.eigenvectorBasis (dimEuc d)).repr

def svCoord (P : Mat d) : Vec d ≃ₗ[ℝ] Vec d :=
  let e := WithLp.linearEquiv 2 ℝ (Vec d)
  (e.symm.trans (rightFrame P).toLinearEquiv).trans e

theorem svCoord_apply (P : Mat d) (x : Vec d) :
    svCoord P x = (rightFrame P (WithLp.toLp 2 x)).ofLp := rfl

theorem svCoord_norm (P : Mat d) (x : Vec d) : eucl (svCoord P x) = eucl x := by
  rw [eucl_as_norm,eucl_as_norm,svCoord_apply,WithLp.toLp_ofLp,LinearIsometryEquiv.norm_map]

theorem svCoord_det (P : Mat d) : |LinearMap.det (svCoord P).toLinearMap| = 1 := by
  let e := WithLp.linearEquiv 2 ℝ (Vec d)
  let f := (rightFrame P).toLinearIsometry
  change |LinearMap.det (e.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e.symm.toLinearMap)| = 1
  rw [LinearMap.det_conj,← LinearMap.normDet_eq_abs_det]
  exact f.normDet_eq_one

theorem svCoord_sq (P : Mat d) (x : Vec d) :
    eucl (P.mulVec x) ^ 2 =
    ∑ i : Fin d, ((eucMap P).singularValues i.val * svCoord P x i)^2 := by
  let T := eucMap P
  let y : Euc d := WithLp.toLp 2 x
  let U := rightFrame P
  rw [eucl_as_norm]
  change ‖T y‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_left,
    ← U.inner_map_map,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  have ev : U (T.adjoint (T y)) i =
      T.singularValues i.val ^ 2 * U y i := by
    rw [T.sq_singularValues_fin (dimEuc d)]
    exact T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply (dimEuc d) y i
  change inner ℝ ((U (T.adjoint (T y))) i) (U y i) = (T.singularValues i.val * U y i)^2
  rw [ev,Real.inner_apply]
  ring

theorem svCoord_bound (P : Mat d) (x : Vec d) (i : Fin d) :
    (eucMap P).singularValues i.val * |svCoord P x i| ≤ eucl (P.mulVec x) := by
  apply le_of_sq_le_sq _ (eucl_norm.nn _)
  rw [mul_pow,sq_abs,← mul_pow,svCoord_sq]
  exact Finset.single_le_sum (f := fun j : Fin d =>
    ((eucMap P).singularValues j.val * svCoord P x j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem svCoord_upper (P : Mat d) (x : Vec d) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i : Fin d, svCoord P x i ≠ 0 → (eucMap P).singularValues i.val ≤ b) :
    eucl (P.mulVec x) ≤ b * eucl x := by
  apply le_of_sq_le_sq _ (mul_nonneg hb (eucl_norm.nn _))
  rw [svCoord_sq,mul_pow,← svCoord_norm P x,eucl_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : svCoord P x i = 0
  · simp [e]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((eucMap P).singularValues_nonneg _) (h i e) 2) (sq_nonneg _)

theorem op_singular [NeZero d] (P : Mat d) : op eucl P = (eucMap P).singularValues 0 := by
  apply le_antisymm
  · exact eucl_norm.op_le _ fun x => svCoord_upper P x ((eucMap P).singularValues_nonneg _)
      fun i _ => (eucMap P).singularValues_antitone (Nat.zero_le i.val)
  let x := (svCoord P).symm (axis 0)
  have e : svCoord P x = axis 0 := (svCoord P).apply_symm_apply _
  have hx : eucl x = 1 := by rw [← svCoord_norm P x,e,eucl_axis]
  have b := (svCoord_bound P x 0).trans (eucl_norm.apply_le _ _)
  simpa only [e,hx,axis,Pi.single_eq_same,abs_one,mul_one,Fin.val_zero] using b

theorem second_nn (P : Mat d) : 0 ≤ second P := (eucMap P).singularValues_nonneg _

theorem second_le [NeZero d] (P : Mat d) : second P ≤ op eucl P := by
  rw [op_singular]
  exact (eucMap P).singularValues_antitone (Nat.zero_le 1)

theorem det_singular (P : Mat d) :
    |P.det| = ∏ i ∈ Finset.range d, (eucMap P).singularValues i := by
  have de : LinearMap.det (eucMap P) = P.det := by
    rw [eucMap,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
  rw [← de,← LinearMap.normDet_eq_abs_det,LinearMap.normDet_eq_prod_singularValues,dimEuc]

theorem planar_det (P : Mat 2) : |P.det| = op eucl P * second P := by
  rw [op_singular,det_singular]
  simp [Finset.prod_range_succ,second,eucMap]

/-- Remove the component in the leading right singular direction. -/
theorem residual [NeZero d] (P : Mat d) (x : Vec d) :
    let y := (svCoord P).symm (axis 0)
    let a := svCoord P x 0
    eucl (P.mulVec (x - a • y)) ≤ second P * eucl x := by
  intro y a
  have e : svCoord P y = axis 0 := (svCoord P).apply_symm_apply _
  have h0 : svCoord P (x - a • y) 0 = 0 := by
    simp [map_sub,map_smul,e,axis,a]
  have le : eucl (x - a • y) ≤ eucl x := by
    apply le_of_sq_le_sq _ (eucl_norm.nn _)
    rw [← svCoord_norm P (x - a • y),eucl_sq,← svCoord_norm P x,eucl_sq]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = 0
    · rw [hi,h0,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
    simp [e,axis,Pi.single_eq_of_ne hi]
  apply le_trans _ (mul_le_mul_of_nonneg_left le (second_nn P))
  apply svCoord_upper P _ (second_nn P)
  intro i hi
  apply (eucMap P).singularValues_antitone
  exact Nat.one_le_iff_ne_zero.mpr fun h => hi (by rwa [show i = 0 from Fin.ext h])

theorem rank_estimate [NeZero d] (P : Mat d) :
    ∃ y, eucl y ≤ op eucl P ∧ ∀ Q : Mat d,
      op eucl (Q * P) ≤ eucl (Q.mulVec y) + op eucl Q * second P := by
  let v := (svCoord P).symm (axis 0)
  have hv : eucl v = 1 := by rw [← svCoord_norm P v,show svCoord P v = _ from
    (svCoord P).apply_symm_apply (axis 0),eucl_axis]
  refine ⟨P.mulVec v,(eucl_norm.op_max P).2 ⟨v,hv,rfl⟩,fun Q => ?_⟩
  obtain ⟨x,hx,e⟩ := (eucl_norm.op_max (Q * P)).1
  let a := svCoord P x 0
  have ha : |a| ≤ 1 := (coord_bound (svCoord P x) 0).trans (by rw [svCoord_norm,hx])
  have br : eucl (P.mulVec (x - a • v)) ≤ second P := by
    simpa only [hx,mul_one] using residual P x
  rw [e]
  have de : (Q * P).mulVec x = a • Q.mulVec (P.mulVec v) +
      Q.mulVec (P.mulVec (x - a • v)) := by
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_sub,Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_smul,add_sub_cancel]
  rw [de]
  apply (eucl_norm.add _ _).trans
  apply add_le_add
  · rw [eucl_norm.smul]
    exact mul_le_of_le_one_left (eucl_norm.nn _) ha
  · exact (eucl_norm.apply_le _ _).trans (mul_le_mul_of_nonneg_left br (eucl_norm.op_nn _))

end FeedbackProof
end
