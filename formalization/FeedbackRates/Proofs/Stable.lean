module

public import FeedbackRates.Proofs.TriRates

/-!
# Decay for triangular matrices and elementary coordinate projections

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Pivot
open Matrix
variable {P Q : Mat d} {x y : Vec d} {a b i j : Fin d} {u : ℝ}

theorem entry_lim {f : ℕ → Mat d} {M : Mat d} :
    Tendsto f atTop (𝓝 M) ↔ ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (M i j)) := by
  change Tendsto (fun n i j => f n i j) atTop (𝓝 (fun i j => M i j)) ↔ _
  exact tendsto_pi_nhds.trans (forall_congr' fun i => tendsto_pi_nhds)

theorem apply_lim {f : ℕ → Mat d} {g : ℕ → Vec d} (a : Tendsto f atTop (𝓝 P))
    (b : Tendsto g atTop (𝓝 x)) :
    Tendsto (fun n => (f n).mulVec (g n)) atTop (𝓝 (P.mulVec x)) :=
  (show Continuous (fun z : Mat d × Vec d => z.1.mulVec z.2) from
    continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (a.prodMk_nhds b)

theorem row_lim {f : ℕ → Mat d} (a : Tendsto f atTop (𝓝 P)) (x : Vec d) :
    Tendsto (fun n => vecMul x (f n)) atTop (𝓝 (vecMul x P)) :=
  (continuous_const.matrix_vecMul continuous_id).continuousAt.tendsto.comp a

theorem stable [NeZero d] (h : P.IsUpperTriangular) (b : ∀ j, |P j j| < 1) :
    Tendsto (fun n : ℕ => P^n) atTop (𝓝 0) := by
  obtain ⟨j,e⟩ := Tri.attains (fun i => |P i i|)
  have a := triangular_rho h (abs_nonneg (P j j)) fun i =>
    (Tri.under (fun i => |P i i|) i).trans e.ge
  obtain ⟨r,l,u⟩ := exists_between (a.trans_lt (b _))
  have p := (rho_nn _).trans_lt l
  have t : Tendsto (fun n : ℕ => op (fun x => ‖x‖) (P^n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one p.le u)
      (Eventually.of_forall fun _ => pi_norm.op_nn _)
    filter_upwards [(rho_limit P).eventually (gt_mem_nhds l),eventually_gt_atTop 0] with n hn a
    exact ((root_lt (pi_norm.op_nn _) p.le a).mp hn).le
  apply entry_lim.mpr
  intro i j
  change Tendsto _ atTop (𝓝 (0:ℝ))
  apply squeeze_zero_norm (fun n => ?_) t
  have b := (norm_le_pi_norm ((P^n).mulVec (axis j)) i).trans (pi_norm.apply_le _ _)
  have hi : ‖axis j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp [axis,Pi.single_apply]
    split <;> simp
  have u := b.trans (mul_le_of_le_one_right (pi_norm.op_nn _) hi)
  simpa [axis,Matrix.mulVec_single_one] using u

theorem invert (h : P.IsUpperTriangular) (b : ∀ j, |P j j| < 1) :
    IsUnit (1-P).det := by
  have t : (1-P).IsUpperTriangular := Matrix.blockTriangular_one.sub h
  rw [isUnit_iff_ne_zero,det_of_isUpperTriangular t]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Matrix.sub_apply,one_apply_eq]
  exact (sub_pos.mpr ((le_abs_self _).trans_lt (b i))).ne'

def E (a : Fin d) := vecMulVec (axis a) (axis a)

@[simp] theorem axis_coord (a : Fin d) (x : Vec d) : dotProduct (axis a) x = x a := by
  simp [axis]

@[simp] theorem coord_axis (x : Vec d) (a : Fin d) : dotProduct x (axis a) = x a := by
  simp [axis]

@[simp] theorem axis_self (a : Fin d) : axis a a = 1 := by simp [axis]

theorem pair_col (x y v : Vec d) : (vecMulVec x y).mulVec v = (dotProduct y v) • x := by
  rw [vecMulVec_mulVec]
  ext i
  simp [mul_comm]

@[simp] theorem E_col (a : Fin d) (x : Vec d) : (E a).mulVec x = x a • axis a := by
  rw [E,pair_col,axis_coord]

@[simp] theorem E_row (a : Fin d) (x : Vec d) : vecMul x (E a) = x a • axis a := by
  rw [E,vecMul_vecMulVec,coord_axis]

theorem E_upper (a : Fin d) : (E a).IsUpperTriangular := by
  intro i j h
  change j < i at h
  by_cases e : i = a
  · subst i
    simp [E,axis,vecMulVec,h.ne]
  simp [E,axis,vecMulVec,e]

theorem E_diag (a j : Fin d) : E a j j = if j = a then 1 else 0 := by
  by_cases e : j = a <;> simp [E,axis,vecMulVec,e]

theorem stable_complement (h : P.IsUpperTriangular) (b : ∀ j, j ≠ a → |P j j| < 1) :
    (1-E a).IsUpperTriangular ∧
    (∀ j, |((1-E a)*P) j j| < 1) ∧ (∀ j, |(P*(1-E a)) j j| < 1) := by
  have c : (1-E a).IsUpperTriangular := Matrix.blockTriangular_one.sub (E_upper _)
  refine ⟨c,fun j => ?_,fun j => ?_⟩ <;>
    simp only [diagonal_mul c h,diagonal_mul h c,Matrix.sub_apply,one_apply_eq,E_diag] <;>
    by_cases e : j = a <;> simp [e] <;> exact b _ e

end Pivot
end FeedbackProof
end
