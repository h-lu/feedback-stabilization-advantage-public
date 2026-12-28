module

public import FeedbackRates.Proofs.Model

/-!
# Finite dimensional norms, compact spheres and operator bounds

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {N M : Vec d → ℝ}

theorem eucl_as_norm (x : Vec d) :
    eucl x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  simp [eucl, EuclideanSpace.norm_eq, Real.norm_eq_abs]

theorem eucl_norm : IsNorm (eucl (d := d)) := by
  refine ⟨fun x => ?_, fun x => ?_, fun c x => ?_, fun x y => ?_⟩
  · rw [eucl_as_norm]
    exact norm_nonneg _
  · simp [eucl_as_norm]
  · rw [eucl_as_norm, eucl_as_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  · rw [eucl_as_norm, eucl_as_norm, eucl_as_norm, WithLp.toLp_add]
    exact norm_add_le _ _

theorem pi_norm : IsNorm (fun x : Vec d => ‖x‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero, fun c x => by simp only [norm_smul, Real.norm_eq_abs],
    norm_add_le⟩

abbrev axis (i : Fin d) : Vec d := Pi.single i 1

theorem axis_ne (i : Fin d) : axis i ≠ 0 := by
  intro e
  simpa [axis] using congrFun e i

theorem basis_sum (x : Vec d) : ∑ i, x i • axis i = x := by
  ext j
  simp [Finset.sum_apply, axis, Pi.single_apply]

namespace IsNorm

theorem nn (h : IsNorm N) (x) : 0 ≤ N x := h.1 x

theorem eq_zero (h : IsNorm N) (x) : N x = 0 ↔ x = 0 := h.2.1 x

theorem zero (h : IsNorm N) : N 0 = 0 := (h.eq_zero 0).2 rfl

theorem pos (h : IsNorm N) {x} (hx : x ≠ 0) : 0 < N x :=
  (h.nn x).lt_of_ne (Ne.symm (mt (h.eq_zero x).1 hx))

theorem smul (h : IsNorm N) (c : ℝ) (x) : N (c • x) = |c| * N x := h.2.2.1 c x

theorem add (h : IsNorm N) (x y) : N (x + y) ≤ N x + N y := h.2.2.2 x y

theorem sum_le (h : IsNorm N) {ι : Type} (s : Finset ι) (f : ι → Vec d) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h.add _ _).trans (add_le_add_right ih _)

theorem basis_bound (h : IsNorm N) (x : Vec d) :
    N x ≤ (∑ i, N (axis i)) * ‖x‖ := by
  calc
    N x = N (∑ i, x i • axis i) := by rw [basis_sum]
    _ ≤ ∑ i, N (x i • axis i) := h.sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [h.smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (h.nn _)

theorem continuous (h : IsNorm N) : Continuous N := by
  let C : NNReal := ⟨∑ i, N (axis i), Finset.sum_nonneg fun _ _ => h.nn _⟩
  suffices LipschitzWith C N from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  have hi (x y : Vec d) : N x - N y ≤ (C : ℝ) * dist x y := by
    rw [dist_eq_norm]
    apply le_trans _ (h.basis_bound (x-y))
    exact sub_le_iff_le_add.mpr (by simpa using h.add (x-y) y)
  intro x y
  rw [Real.dist_eq, abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr (by rw [dist_comm]; linarith [hi y x]), hi x y⟩

theorem unit_ne (h : IsNorm N) {x} (hx : N x = 1) : x ≠ 0 := by
  rintro rfl
  rw [h.zero] at hx
  exact zero_ne_one hx

theorem unit (h : IsNorm N) {x} (hx : x ≠ 0) : N ((N x)⁻¹ • x) = 1 := by
  rw [h.smul, abs_of_pos (inv_pos.mpr (h.pos hx)), inv_mul_cancel₀ (h.pos hx).ne']

theorem sphere_ne [NeZero d] (h : IsNorm N) : {x | N x = 1}.Nonempty :=
  ⟨_, h.unit (axis_ne 0)⟩

theorem sphere_compact (h : IsNorm N) : IsCompact {x | N x = 1} := by
  let f := fun x => (N x)⁻¹ • x
  have hcont : ContinuousOn f (Metric.sphere (0 : Vec d) 1) := by
    refine (h.continuous.continuousOn.inv₀ ?_).smul continuousOn_id
    exact fun x hx => (h.pos (pi_norm.unit_ne (by simpa [Metric.mem_sphere] using hx))).ne'
  have him : {x | N x = 1} = f '' Metric.sphere (0 : Vec d) 1 := by
    ext x
    constructor
    · intro hx
      have hp := norm_pos_iff.mpr (h.unit_ne hx)
      refine ⟨_, Metric.mem_sphere.mpr ((dist_zero_right _).trans (pi_norm.unit (h.unit_ne hx))), ?_⟩
      change N x = 1 at hx
      unfold f
      rw [h.smul, hx, mul_one, abs_of_pos (inv_pos.mpr hp), inv_inv, smul_inv_smul₀ hp.ne']
    · rintro ⟨y,hy,rfl⟩
      exact h.unit (pi_norm.unit_ne (by simpa [Metric.mem_sphere] using hy))
  rw [him]
  exact (isCompact_sphere _ _).image_of_continuousOn hcont

theorem max_on [NeZero d] (h : IsNorm N) {f : Vec d → ℝ} (hf : Continuous f) :
    IsGreatest {v | ∃ x, N x = 1 ∧ v = f x} (sSup {v | ∃ x, N x = 1 ∧ v = f x}) := by
  obtain ⟨x,hx,hmax⟩ := h.sphere_compact.exists_isMaxOn h.sphere_ne hf.continuousOn
  have e : IsGreatest {v | ∃ x, N x = 1 ∧ v = f x} (f x) := by
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  rw [e.csSup_eq]
  exact e

theorem bound_of_unit (h : IsNorm N) {f : Vec d → ℝ} {C : ℝ}
    (hom : ∀ (c : ℝ) x, f (c • x) = |c| * f x) (b : ∀ x, N x = 1 → f x ≤ C)
    (x : Vec d) : f x ≤ C * N x := by
  by_cases hx : x = 0
  · subst x
    simpa [h.zero] using (hom 0 0).le
  have t := b _ (h.unit hx)
  rw [hom, abs_of_pos (inv_pos.mpr (h.pos hx)), inv_mul_le_iff₀ (h.pos hx), mul_comm] at t
  exact t

theorem dominates [NeZero d] (h : IsNorm N) (g : IsNorm M) :
    ∃ C > 0, ∀ x, M x ≤ C * N x := by
  have e := h.max_on g.continuous
  obtain ⟨y,hy,ey⟩ := e.1
  exact ⟨_, ey.symm ▸ g.pos (h.unit_ne hy), h.bound_of_unit g.smul
    (fun x hx => e.2 ⟨x,hx,rfl⟩)⟩

theorem op_max [NeZero d] (h : IsNorm N) (P : Mat d) :
    IsGreatest {v | ∃ x, N x = 1 ∧ v = N (P.mulVec x)} (op N P) :=
  h.max_on (h.continuous.comp (continuous_const.matrix_mulVec continuous_id))

theorem op_nn [NeZero d] (h : IsNorm N) (P : Mat d) : 0 ≤ op N P := by
  obtain ⟨x,_,e⟩ := (h.op_max P).1
  rw [e]
  exact h.nn _

theorem apply_le [NeZero d] (h : IsNorm N) (P : Mat d) (x : Vec d) :
    N (P.mulVec x) ≤ op N P * N x :=
  h.bound_of_unit (f := fun x => N (P.mulVec x))
    (fun c y => by rw [Matrix.mulVec_smul, h.smul]) (fun y hy => (h.op_max P).2 ⟨y,hy,rfl⟩) x

theorem op_le [NeZero d] (h : IsNorm N) (P : Mat d) {C : ℝ}
    (hb : ∀ x, N (P.mulVec x) ≤ C * N x) : op N P ≤ C := by
  obtain ⟨x,hx,e⟩ := (h.op_max P).1
  simpa only [e,hx,mul_one] using hb x

theorem op_mul [NeZero d] (h : IsNorm N) (P Q : Mat d) :
    op N (P*Q) ≤ op N P * op N Q := by
  apply h.op_le
  intro x
  rw [← Matrix.mulVec_mulVec, mul_assoc]
  exact (h.apply_le P _).trans (mul_le_mul_of_nonneg_left (h.apply_le Q x) (h.op_nn _))

theorem op_smul [NeZero d] (h : IsNorm N) (c : ℝ) (P : Mat d) :
    op N (c • P) = |c| * op N P := by
  apply le_antisymm
  · apply h.op_le
    intro x
    rw [Matrix.smul_mulVec, h.smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.apply_le P x) (abs_nonneg c)
  · obtain ⟨x,hx,e⟩ := (h.op_max P).1
    simpa only [Matrix.smul_mulVec, h.smul, e,hx,mul_one] using h.apply_le (c • P) x

theorem op_one [NeZero d] (h : IsNorm N) : op N 1 = 1 := by
  obtain ⟨x,hx,e⟩ := (h.op_max 1).1
  simpa [hx] using e

theorem op_zero [NeZero d] (h : IsNorm N) : op N 0 = 0 := by
  obtain ⟨x,_,e⟩ := (h.op_max 0).1
  simpa [h.zero] using e

end IsNorm
end FeedbackProof
end
