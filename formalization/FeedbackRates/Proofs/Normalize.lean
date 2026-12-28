module

public import FeedbackRates.Proofs.PlaneCost

/-!
# Removal and restoration of determinant costs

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

theorem cost_factor (A : Family m 2) (i : Fin m) (p : (A i).det ≠ 0) :
    exp (-costs A i) ^ 2 = |(A i).det|⁻¹ := by
  rw [Real.exp_neg,costs,Real.exp_half,Real.exp_log (abs_pos.mpr p),inv_pow,
    Real.sq_sqrt (abs_nonneg _)]

theorem normal_unit (g : regular B) : unimod (normal B) := by
  intro i
  rw [normal,scale,Matrix.det_smul,Fintype.card_fin,cost_factor B i (g i),abs_mul,
    abs_inv,abs_abs,inv_mul_cancel₀ (abs_pos.mpr (g i)).ne']

@[simp] theorem restore (A : Family m 2) : scale (normal A) (costs A) = A := by
  ext1 i
  simp [normal,scale,Real.exp_neg,smul_inv_smul₀ (Real.exp_pos _).ne']

theorem remove (A : Family m 2) (c : Vec m) :
    scale A c = scale (normal A) (fun i => c i + costs A i) := by
  conv => lhs; rw [← restore A]
  exact compose _ _ _

theorem normal_det (A : Family m 2) (i : Fin m) (p : 0 < (A i).det) :
    (normal A i).det = 1 := by
  rw [normal,scale,Matrix.det_smul,Fintype.card_fin,cost_factor A i p.ne',
    abs_of_pos p,inv_mul_cancel₀ p.ne']

theorem normal_trace (A : Family m 2) (i : Fin m) (p : 0 < (A i).det) :
    (normal A i).trace^2 = (A i).trace^2 / (A i).det := by
  rw [normal,scale,Matrix.trace_smul,smul_eq_mul,mul_pow,cost_factor A i p.ne',
    abs_of_pos p,mul_comm,div_eq_mul_inv]

theorem trace_rat (A : Family m 2) (i : Fin m) (q : rational A) (p : 0 < (A i).det) :
    ∃ r : ℚ, (normal A i).trace^2 = r := by
  choose f hf using q i
  rw [normal_trace _ _ p,Matrix.trace_fin_two,Matrix.det_fin_two]
  refine ⟨(f 0 0 + f 1 1)^2 / (f 0 0 * f 1 1 - f 0 1 * f 1 0),?_⟩
  simp only [hf,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_sub,Rat.cast_add]

end Plane
end FeedbackProof
end
