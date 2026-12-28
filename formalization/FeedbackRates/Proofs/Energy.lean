module

public import FeedbackRates.Proofs.Weights

/-!
# Averaging the squared discrepancy over the first dilation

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

variable {S T : Finset ℝ} {ν : ℝ → ℝ}

def pair (S : Finset ℝ) (γ R d u : ℝ) :=
  ∫ t, diff S γ R t * diff S γ R (t+(1+u)*d)

def mixture (S T : Finset ℝ) (ν : ℝ → ℝ) (r u t : ℝ) :=
  ∑ y ∈ T, ν y * flat S r (t+(1+u)*y)

def energy (S T : Finset ℝ) (ν : ℝ → ℝ) (γ R u : ℝ) :=
  ∫ t, (mixture S T ν (fine γ R) u t - mixture S T ν (eta γ R) u t)^2

theorem mix_int (S T : Finset ℝ) (ν : ℝ → ℝ) (r u : ℝ) :
    Integrable (mixture S T ν r u) :=
  integrable_finsetSum T fun _ _ => ((flat_i _ _).comp_add_right _).const_mul _

theorem mix_ms (S T : Finset ℝ) (ν : ℝ → ℝ) (r u : ℝ) :
    Measurable (mixture S T ν r u) :=
  Finset.measurable_fun_sum T fun y _ =>
    ((flat_m _ _).comp (Continuous.measurable (by fun_prop))).const_mul _

theorem mix_nn (S : Finset ℝ) (w : Weights T ν M γ R) {r : ℝ} (pr : 0 < r) (u t : ℝ) :
    0 ≤ mixture S T ν r u t := Finset.sum_nonneg fun _ _ =>
  mul_nonneg (w.nn _) (flat_nn _ pr _)

theorem energy_nn (S T : Finset ℝ) (ν : ℝ → ℝ) (γ R u : ℝ) :
    0 ≤ energy S T ν γ R u := integral_nonneg (fun _ => sq_nonneg _)

namespace Spacing
variable (p : Spacing S M γ R)
include p

theorem pair_i (d : ℝ) : IntegrableOn (pair S γ R d) U :=
  (cross_int (diff_i S γ R) (diff_m S γ R) p.diff_sup d).integral_prod_left

theorem pair_avg (d : ℝ) :
    (∫ u in U, pair S γ R d u) ≤ 206*factor M γ R*loss γ R d := by
  have cr := cross_int (diff_i S γ R) (diff_m S γ R) p.diff_sup d
  let A := 103*factor M γ R*loss γ R d
  have pa : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) p.pf.le) (loss_nn p.pr _ _)
  unfold pair
  rw [integral_integral_swap cr]
  calc
    _ ≤ ∫ t, |diff S γ R t| * A := by
      apply integral_mono cr.integral_prod_right ((diff_i _ _ _).abs.mul_const A)
      intro t
      change (∫ u in U, diff S γ R t * diff S γ R (t+(1+u)*d)) ≤ _
      rw [integral_const_mul]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (p.unit_diff d t) (abs_nonneg _)
    _ ≤ 2 * A := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right p.diff_abs_int pa
    _ = _ := by unfold A; ring

theorem pair_translate (y z u : ℝ) :
    Integrable (fun t => diff S γ R (t+(1+u)*y) * diff S γ R (t+(1+u)*z)) ∧
    (∫ t, diff S γ R (t+(1+u)*y) * diff S γ R (t+(1+u)*z)) = pair S γ R (z-y) u := by
  constructor
  · exact ((diff_i _ _ _).comp_add_right _).mul_bdd
      ((diff_i _ _ _).comp_add_right _).aestronglyMeasurable
      (c := 103 * factor M γ R / eta γ R) (ae_of_all _ fun t => p.diff_sup _)
  unfold pair
  rw [← integral_add_right_eq_self (μ := volume)
    (fun t => diff S γ R t * diff S γ R (t+(1+u)*(z-y))) ((1+u)*y)]
  apply integral_congr_ae
  filter_upwards with t
  rw [show t+(1+u)*y+(1+u)*(z-y) = t+(1+u)*z by ring]

def term (S : Finset ℝ) (ν : ℝ → ℝ) (γ R u y z t : ℝ) :=
  ν y * (ν z * (diff S γ R (t+(1+u)*y) * diff S γ R (t+(1+u)*z)))

omit p in
theorem expand_square (S T : Finset ℝ) (ν : ℝ → ℝ) (γ R u t : ℝ) :
    (mixture S T ν (fine γ R) u t - mixture S T ν (eta γ R) u t)^2 =
      ∑ y ∈ T, ∑ z ∈ T, term S ν γ R u y z t := by
  simp only [mixture,← Finset.sum_sub_distrib,← mul_sub,sq,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  unfold term diff
  ring

theorem term_i (ν : ℝ → ℝ) (u y z : ℝ) : Integrable (term S ν γ R u y z) :=
  (((p.pair_translate y z u).1).const_mul _).const_mul _

theorem sq_i (T : Finset ℝ) (ν : ℝ → ℝ) (u : ℝ) :
    Integrable (fun t => (mixture S T ν (fine γ R) u t - mixture S T ν (eta γ R) u t)^2) := by
  simp_rw [expand_square]
  exact integrable_finsetSum T fun _ _ => integrable_finsetSum T fun _ _ => p.term_i _ _ _ _

theorem expand_energy (T : Finset ℝ) (ν : ℝ → ℝ) (u : ℝ) :
    energy S T ν γ R u = ∑ y ∈ T, ν y * ∑ z ∈ T, ν z * pair S γ R (z-y) u := by
  unfold energy
  simp_rw [expand_square]
  rw [integral_finsetSum T (fun y _ => integrable_finsetSum T fun z _ => p.term_i ν u y z)]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_finsetSum T (fun z _ => p.term_i ν u y z),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold term
  rw [integral_const_mul,integral_const_mul,(p.pair_translate y z u).2]


theorem energy_i (T : Finset ℝ) (ν : ℝ → ℝ) :
    IntegrableOn (energy S T ν γ R) U := by
  have e : energy S T ν γ R =
      fun u => ∑ y ∈ T, ν y * ∑ z ∈ T, ν z * pair S γ R (z-y) u := funext (p.expand_energy T ν)
  rw [e]
  exact integrable_finsetSum T fun y _ => (integrable_finsetSum T fun z _ =>
    (p.pair_i (z-y)).const_mul (ν z)).const_mul (ν y)

theorem energy_avg (w : Weights T ν M γ R) :
    (∫ u in U, energy S T ν γ R u) ≤ 1442 * M^2 * R^(-124*delta γ) := by
  have pm := p.pm
  have pr := p.pr
  have pf := p.pf
  let A := 206 * factor M γ R
  have e (y : ℝ) : (∫ u in U, ν y * ∑ z ∈ T, ν z * pair S γ R (z-y) u) ≤
      ν y * (1442 * M^2 * R^(-124*delta γ)) := by
    rw [integral_const_mul,integral_finsetSum T (fun z _ => (p.pair_i (z-y)).const_mul (ν z))]
    apply mul_le_mul_of_nonneg_left _ (w.nn _)
    calc
      _ ≤ ∑ z ∈ T, A * (ν z * loss γ R (z-y)) := by
        apply Finset.sum_le_sum
        intro z _
        rw [integral_const_mul,mul_left_comm A]
        exact mul_le_mul_of_nonneg_left (p.pair_avg _) (w.nn _)
      _ ≤ A * (7*M*R^(-125*delta γ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (p.loss_bound w y) (by unfold A; positivity)
      _ = _ := by
        unfold A factor
        rw [show -124*delta γ = delta γ + -125*delta γ by ring,Real.rpow_add pr]
        ring
  simp_rw [p.expand_energy]
  rw [integral_finsetSum T (fun y _ => (integrable_finsetSum T fun z _ =>
    (p.pair_i (z-y)).const_mul (ν z)).const_mul (ν y))]
  exact (Finset.sum_le_sum (fun y _ => e y)).trans_eq (by rw [← Finset.sum_mul,w.sum,one_mul])

end Spacing

end Net
end FeedbackProof
end
