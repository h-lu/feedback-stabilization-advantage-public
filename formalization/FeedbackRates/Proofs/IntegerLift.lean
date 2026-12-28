module

public import FeedbackRates.Proofs.VaryLift
public import FeedbackRates.Proofs.PlaneCost

/-!
# Integral endpoints of the lifted rays

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Lift
variable {K N n : ℕ} {p r u t z : ℝ} {f : Vec m}

open Real (exp log)

def factor (m K : ℕ) := (m:ℝ)^2*K/(m:ℝ)^tilt m K

def prices (m K : ℕ) (t : ℝ) := fun i =>
  (log (factor m K)+(tilt m K-1/2)*log |slope m K i|)/t

theorem factor_pos (hm : 2 ≤ m) (hk : admissibleK m K) : 0 < factor m K := by
  have h := (Nat.cast_nonneg (α := ℝ) m).trans_lt (affine_params hm hk).2.1
  unfold factor
  positivity

theorem tilt_id (hm : 2 ≤ m) (hk : admissibleK m K) : (K:ℝ)^tilt m K = m := by
  have p := (affine_params hm hk).1
  have k := p.trans (affine_params hm hk).2.1
  rw [tilt,Real.rpow_def_of_pos (zero_lt_one.trans k),mul_div_cancel₀ _
    (Real.log_pos k).ne',Real.exp_log (zero_lt_one.trans p)]

theorem integral_factors (hm : 2 ≤ m) (hk : admissibleK m K) (i : Fin m) :
    let a := slope m K i
    let v := factor m K * |a|^(tilt m K-1)
    (∃ z : ℤ, v = z) ∧ ∃ z : ℤ, v*a = z := by
  have b := (affine_params hm hk).2.2.2.1
  have k := (Nat.cast_nonneg (α := ℝ) m).trans_lt (affine_params hm hk).2.1
  have g := tilt_id hm hk
  have n := slope_ne hm hk i
  dsimp only
  rw [Real.rpow_sub_one (abs_ne_zero.mpr n),factor,slope]
  split_ifs
  · rw [neg_div,abs_neg,abs_of_pos b,Real.div_rpow (by positivity) (by positivity),g]
    exact ⟨⟨(K:ℤ)^2,by push_cast; field_simp⟩,⟨-(m:ℤ)*K,by push_cast; field_simp⟩⟩
  · rw [abs_of_pos (by positivity : 0 < (m:ℝ)*K),Real.mul_rpow (by positivity) (by positivity),g]
    exact ⟨⟨(m:ℤ)^2,by push_cast; field_simp⟩,⟨(m:ℤ)^3*K,by push_cast; field_simp⟩⟩
  rw [abs_of_pos (by positivity : 0 < (m:ℝ))]
  exact ⟨⟨(m:ℤ)*K,by push_cast; field_simp⟩,⟨(m:ℤ)^2*K,by push_cast; field_simp⟩⟩

theorem integer_point (hm : 2 ≤ m) (hk : admissibleK m K) :
    integral (factor m K • lifts m K (tilt m K)) := by
  intro i j l
  obtain ⟨⟨a,ea⟩,b,eb⟩ := integral_factors hm hk i
  rw [Pi.smul_apply,lifts,smul_smul]
  fin_cases j <;> fin_cases l
  · exact ⟨b,eb⟩
  · exact ⟨a*i.val,by simp [ea]⟩
  · exact ⟨0,by simp⟩
  exact ⟨a,by simp [ea]⟩

theorem ray_path (hm : 2 ≤ m) (hk : admissibleK m K) (pt : 0 < t) (u : ℝ) :
    ray (lifts m K (1/2)) (prices m K t) (u*t) =
    exp (u*log (factor m K)) • lifts m K (segment m K u) := by
  ext1 i
  change exp (u*t*prices m K t i) • lift (slope m K) (1/2) i =
    exp (u*log (factor m K)) • lift (slope m K) (segment m K u) i
  rw [compare (slope_ne hm hk) (segment m K u) (1/2),smul_smul,
    Real.rpow_def_of_pos (abs_pos.mpr (slope_ne hm hk i)),← Real.exp_add]
  unfold prices segment
  congr 2
  field_simp
  ring

theorem ray_end (hm : 2 ≤ m) (hk : admissibleK m K) (pt : 0 < t) :
    ray (lifts m K (1/2)) (prices m K t) t = factor m K • lifts m K (tilt m K) := by
  simpa only [one_mul,Real.exp_log (factor_pos hm hk),segment,sub_self,zero_div,zero_add]
    using ray_path hm hk pt 1

theorem ray_gap (hm : 2 ≤ m) (hk : admissibleK m K) (pt : 0 < t) (u : ℝ) :
    gap (lifts m K (1/2)) (prices m K t) (u*t) =
    log (L (lifts m K (segment m K u)) / F (lifts m K (segment m K u))) := by
  let : NeZero m := ⟨by omega⟩
  rw [gap,ray_path hm hk pt]
  obtain ⟨f,l⟩ := common_scale (lifts m K (segment m K u)) (Real.exp_pos (u*log (factor m K)))
  rw [f,l,mul_div_mul_left _ _ (Real.exp_pos _).ne']

end Lift
end FeedbackProof
end
