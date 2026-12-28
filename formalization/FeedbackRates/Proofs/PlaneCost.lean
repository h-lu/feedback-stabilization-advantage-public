module

public import FeedbackRates.Proofs.UnitPlane
public import FeedbackRates.Proofs.Reweight
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Costs, distortion and positive rates in the plane

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Plane
open Real (exp log)
variable {B : Family m 2} {c b : Vec m} {s t u r a h D ε δ : ℝ} {w v : Word m} {x : Vec 2} {n : ℕ}

theorem cost_add (b c : Vec m) (w : Word m) :
    cost (fun i => b i + c i) w = cost b w + cost c w := by
  induction w with
  | nil => simp [cost]
  | cons i w ih =>
    simp only [cost,List.map_cons,List.sum_cons] at *
    linarith

theorem cost_mul (t : ℝ) (c : Vec m) (w : Word m) :
    cost (fun i => t*c i) w = t*cost c w := by
  induction w with
  | nil => simp [cost]
  | cons i w ih =>
    simp only [cost,List.map_cons,List.sum_cons,mul_add] at *
    rw [ih]

theorem cost_append (c : Vec m) (u v : Word m) :
    cost c (u ++ v) = cost c u + cost c v := by simp [cost]

theorem cost_rep (c : Vec m) (w : Word m) (n : ℕ) :
    cost c (repeatWord w n) = n*cost c w := by
  induction n with
  | zero => simp [repeatWord,cost]
  | succ n ih =>
    unfold repeatWord at *
    rw [List.replicate_succ,List.flatten_cons,cost_append,ih]
    push_cast
    ring

theorem cost_abs (b : ∀ i, |c i| ≤ D) (w : Word m) :
    |cost c w| ≤ D*w.length := by
  induction w with
  | nil => simp [cost]
  | cons i w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
    exact (abs_add_le _ _).trans (add_le_add (b i) ih)

theorem cost_shift (c : Vec m) (s : ℝ) (w : Word m) :
    cost (fun i => c i+s) w = cost c w+s*w.length := by
  rw [cost_add]
  simp [cost,List.map_const',mul_comm]

theorem length_pos (n : w ≠ []) : 0 < (w.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr n

theorem op_pos (g : unimod B) (w : Word m) : 0 < op eucl (prod B w) :=
  zero_lt_one.trans_le (unimod_op g w)

theorem dir_pos (g : unimod B) (hx : eucl x = 1) (w : Word m) :
    0 < eucl ((prod B w).mulVec x) := by
  have i := Matrix.mulVec_injective_of_isUnit ((prod B w).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (regular_prod (unimod_regular g) w)))
  apply eucl_norm.pos
  intro e
  exact eucl_norm.unit_ne hx (i (by rw [e,Matrix.mulVec_zero]))

theorem d_nn (g : unimod B) (w : Word m) : 0 ≤ distortion B w :=
  Real.log_nonneg (unimod_op g w)

theorem d_append (g : unimod B) (u v : Word m) :
    distortion B (u ++ v) ≤ distortion B u + distortion B v := by
  unfold distortion
  rw [← Real.log_mul (op_pos g _).ne' (op_pos g _).ne',mul_comm]
  apply Real.log_le_log (op_pos g _)
  rw [prod_append]
  exact eucl_norm.op_mul _ _

theorem d_rep (g : unimod B) (w : Word m) (n : ℕ) :
    distortion B (repeatWord w n) ≤ n*distortion B w := by
  induction n with
  | zero => simp [repeatWord,distortion,eucl_norm.op_one]
  | succ n ih =>
    unfold repeatWord at *
    rw [List.replicate_succ,List.flatten_cons]
    apply (d_append g _ _).trans
    push_cast
    linarith

theorem scaled_op (g : unimod B) (c : Vec m) (w : Word m) :
    op eucl (prod (scale B c) w) = exp (cost c w + distortion B w) := by
  rw [prod_scale,eucl_norm.op_smul,abs_of_pos (Real.exp_pos _),Real.exp_add,
    distortion,Real.exp_log (op_pos g _)]

theorem scaled_dir (g : unimod B) (c : Vec m) (hx : eucl x = 1) (w : Word m) :
    eucl ((prod (scale B c) w).mulVec x) = exp (cost c w + directional B x w) := by
  rw [prod_scale,Matrix.smul_mulVec,eucl_norm.smul,abs_of_pos (Real.exp_pos _),Real.exp_add,
    directional,Real.exp_log (dir_pos g hx _)]

theorem dir_cont (g : unimod B) (hx : eucl x = 1) (w : Word m) :
    ContinuousAt (fun x => directional B x w) x :=
  (eucl_norm.continuous.comp (continuous_const.matrix_mulVec continuous_id)).continuousAt.log
    (dir_pos g hx w).ne'

theorem compose (B : Family m d) (b c : Vec m) :
    scale (scale B c) b = scale B (fun i => b i+c i) := by
  ext1 i
  simp only [scale,smul_smul,Real.exp_add]

theorem scaled_regular {A : Family m d} (h : regular A) (c : Vec m) : regular (scale A c) := by
  intro i
  unfold scale
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (h i)

theorem regular_F [NeZero m] [NeZero d] {A : Family m d} (h : regular A) : 0 < F A := by
  apply lt_of_lt_of_le _ (det_lower h)
  apply Real.rpow_pos_of_pos
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (abs_pos.mpr (h i))) Finset.univ_nonempty

theorem regular_L [NeZero m] [NeZero d] {A : Family m d} (h : regular A) : 0 < L A :=
  (regular_F h).trans_le (F_le_L _)

variable [NeZero m]

theorem F_pos (g : unimod B) (c : Vec m) : 0 < F (scale B c) :=
  regular_F (scaled_regular (unimod_regular g) _)

theorem L_pos (g : unimod B) (c : Vec m) : 0 < L (scale B c) :=
  regular_L (scaled_regular (unimod_regular g) _)

theorem L_lb (g : unimod B) (c : Vec m) (w : Word m) :
    log (L (scale B c))*w.length ≤ cost c w + distortion B w := by
  rw [← Real.exp_le_exp,mul_comm,Real.exp_nat_mul,Real.exp_log (L_pos g c),← scaled_op g]
  exact L_pow _ eucl_norm _

theorem ray_positive (g : unimod B) (c : Vec m) (t : ℝ) :
    0 < F (ray B c t) ∧ 0 < L (ray B c t) ∧
    (0 < gap B c t ↔ F (ray B c t) < L (ray B c t)) := by
  have f : 0 < F (ray B c t) := F_pos g _
  have l : 0 < L (ray B c t) := L_pos g _
  exact ⟨f,l,(Real.log_pos_iff (div_nonneg l.le f.le)).trans (one_lt_div f)⟩

end Plane

theorem prove_rayContinuity :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (c : Fin m → ℝ) (s t : ℝ),
      let C := sSup (Set.range fun i => |c i|)
      |ell B c s - ell B c t| ≤ C * |s - t| ∧
      |Real.log (F (ray B c s)) - Real.log (F (ray B c t))| ≤ C * |s - t| := by
  intro m hm B g c s t
  let : NeZero m := ⟨hm.ne'⟩
  have u := ray_difference B c s t (cost_max c)
  have v := ray_difference B c t s (cost_max c)
  rw [abs_sub_comm t] at v
  exact ⟨distance_factor (Plane.L_pos g _) (Plane.L_pos g _) u.2 v.2,
    distance_factor (Plane.F_pos g _) (Plane.F_pos g _) u.1 v.1⟩

end FeedbackProof
end
