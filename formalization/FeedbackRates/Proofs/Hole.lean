module

public import FeedbackRates.Proofs.NetBox
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Average length of the overlap of a hole with its random translate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
namespace Net
open MeasureTheory
variable {n k : ℕ} {X Y : Set ℝ} {M γ R η ρ : ℝ}

variable {d A B : ℝ} {H : Set ℝ} {f g : ℝ → ℝ}

/-- Average over a unit interval, for either sign of the slope. -/
theorem unit_change (f : ℝ → ℝ) (t : ℝ) (hd : d ≠ 0) :
    ∃ a b : ℝ, b-a = |d| ∧
      (∫ u in U, f (t + (1+u)*d)) = |d|⁻¹ * ∫ x in Icc a b, f x := by
  have e : (∫ u in U, f (t + (1+u)*d)) =
      d⁻¹ * ∫ x in (t+d)..(d+(t+d)), f x := by
    rw [show (fun u => f (t+(1+u)*d)) = fun u => f (d*u+(t+d)) by
      ext; congr 1; ring,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_add f hd,smul_eq_mul,mul_zero,zero_add,mul_one]
  rcases hd.lt_or_gt with h|h
  · refine ⟨d+(t+d),t+d,by rw [abs_of_neg h]; ring,?_⟩
    rw [e,abs_of_neg h,intervalIntegral.integral_of_ge (by linarith),
      integral_Icc_eq_integral_Ioc,inv_neg]
    ring
  exact ⟨t+d,d+(t+d),by rw [abs_of_pos h]; ring,by
    rw [e,abs_of_pos h,intervalIntegral.integral_of_le (by linarith),integral_Icc_eq_integral_Ioc]⟩

abbrev unitMeasure := (volume : Measure ℝ).restrict U

theorem bounded_unit {A : ℝ} (m : Measurable f) (b : ∀ x, |f x| ≤ A) : IntegrableOn f U :=
  (unit_const A).mono' m.aestronglyMeasurable (ae_of_all _ fun x => b x)

theorem cross_int (hf : Integrable f) (mg : Measurable g) (bg : ∀ x, |g x| ≤ B) (d : ℝ) :
    Integrable (Function.uncurry fun (u t : ℝ) => f t * g (t + (1+u)*d))
      (unitMeasure.prod volume) := by
  have h : Integrable (fun p : ℝ × ℝ => f p.2) (unitMeasure.prod volume) := by
    simpa only [one_mul] using (unit_const 1).mul_prod hf
  exact h.mul_bdd (c := B)
    (mg.comp (show Measurable (fun p : ℝ × ℝ => p.2 + (1+p.1)*d) from
      Continuous.measurable (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun p => bg _)

def holes (H : Set ℝ) (d u : ℝ) := H ∩ (fun t => t + (1+u)*d) ⁻¹' H

theorem holes_ms (m : MeasurableSet H) (d u : ℝ) :
    MeasurableSet (holes H d u) := m.inter (m.preimage (Continuous.measurable (by fun_prop)))

theorem holes_avg (m : MeasurableSet H) (fin : volume H ≠ ⊤) (hd : d ≠ 0) :
    IntegrableOn (fun u => volume.real (holes H d u)) U ∧
      (∫ u in U, volume.real (holes H d u)) ≤ (volume.real H)^2 / |d| := by
  let f := H.indicator (1 : ℝ → ℝ)
  have hf : Integrable f := ind_int m fin
  have mf : Measurable f := measurable_one.indicator m
  have nn (x) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have bg (x) : |f x| ≤ 1 := by
    by_cases h : x ∈ H <;> simp [f,h]
  have cr := cross_int hf mf bg d
  have e : (fun u => volume.real (holes H d u)) =
      fun u => ∫ t, f t * f (t+(1+u)*d) := by
    ext u
    rw [← integral_indicator_one (holes_ms m d u)]
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : t ∈ H <;> by_cases b : t + (1+u)*d ∈ H <;> simp [f,h,holes,b]
  rw [e]
  refine ⟨cr.integral_prod_left,?_⟩
  rw [integral_integral_swap cr]
  calc
    _ ≤ ∫ t, f t * (|d|⁻¹ * volume.real H) := by
      apply integral_mono cr.integral_prod_right (hf.mul_const _)
      intro t
      change (∫ u in U, f t * f (t+(1+u)*d)) ≤ _
      obtain ⟨a,b,_,eq⟩ := unit_change f t hd
      rw [integral_const_mul,eq]
      apply mul_le_mul_of_nonneg_left _ (nn t)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (setIntegral_le_integral hf (ae_of_all _ nn)).trans_eq (integral_indicator_one m)
    _ = _ := by
      rw [integral_mul_const,show (∫ t, f t) = volume.real H from integral_indicator_one m]
      ring

end Net
end FeedbackProof
end
