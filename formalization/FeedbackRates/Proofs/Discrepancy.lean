module

public import FeedbackRates.Proofs.Bumps

/-!
# Cancellation between the two interval densities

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

variable {S : Finset ℝ} {r x a b d : ℝ}

theorem bump_gap (p : 0 < r) (h : r ≤ η) (a b x : ℝ) :
    |(∫ t in Icc a b, bump r x t) - ∫ t in Icc a b, bump η x t| ≤
      (if x ∈ Icc (a-η) (a+η) then (1:ℝ) else 0) +
      (if x ∈ Icc (b-η) (b+η) then (1:ℝ) else 0) := by
  have pe := p.trans_le h
  have aux : |(∫ t in Icc a b, bump r x t) - ∫ t in Icc a b, bump η x t| ≤ 1 := by
    have nn (r : ℝ) (pr : 0 < r) : 0 ≤ ∫ t in Icc a b, bump r x t :=
      integral_nonneg (bump_nn pr _)
    rw [abs_le]
    constructor <;> linarith [nn r p,nn η pe,bump_le p x (Icc a b),bump_le pe x (Icc a b)]
  split_ifs with ha hb hb
  · linarith
  · linarith
  · linarith
  by_cases e : x ∈ Icc (a-η) (b+η)
  · have u : a+η ≤ x := le_of_not_gt fun g => ha ⟨e.1,g.le⟩
    have v : x ≤ b-η := le_of_not_gt fun g => hb ⟨g.le,e.2⟩
    rw [bump_on p (show x ∈ Icc (a+r) (b-r) from ⟨by linarith,by linarith⟩),
      bump_on pe (show x ∈ Icc (a+η) (b-η) from ⟨u,v⟩)]
    simp
  have e' : x ∉ Icc (a-r) (b+r) := fun g => e ⟨by linarith [g.1],by linarith [g.2]⟩
  rw [bump_off e,bump_off e']
  simp

def diff (S : Finset ℝ) (γ R t : ℝ) := flat S (fine γ R) t - flat S (eta γ R) t

theorem diff_m (S : Finset ℝ) (γ R : ℝ) : Measurable (diff S γ R) :=
  (flat_m _ _).sub (flat_m _ _)

theorem diff_i (S : Finset ℝ) (γ R : ℝ) : Integrable (diff S γ R) :=
  (flat_i _ _).sub (flat_i _ _)

namespace Spacing
variable (p : Spacing S M γ R)
include p

theorem abs_diff (t : ℝ) : |diff S γ R t| ≤ flat S (fine γ R) t + flat S (eta γ R) t :=
  (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (flat_nn S p.small t),abs_of_nonneg (flat_nn S p.pe t)])

theorem diff_sup (t : ℝ) : |diff S γ R t| ≤ 103 * factor M γ R / eta γ R := by
  have pe := p.pe
  have pf := p.pf
  apply (p.abs_diff t).trans ((add_le_add (p.thin t) (p.thick t)).trans _)
  field_simp
  linarith [p.pe₁]

theorem diff_abs_int : (∫ t, |diff S γ R t|) ≤ 2 := by
  apply le_trans (integral_mono (diff_i _ _ _).abs
    ((flat_i S (fine γ R)).add (flat_i S (eta γ R))) (p.abs_diff))
  simp only [Pi.add_apply]
  rw [integral_add (flat_i _ _) (flat_i _ _),flat_int _ p.small p.ps,flat_int _ p.pe p.ps]
  norm_num

theorem diff_interval (ab : a ≤ b) (le : R⁻¹ ≤ b-a) :
    |∫ t in Icc a b, diff S γ R t| ≤ 6 * factor M γ R * (b-a) := by
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono (diff_i _ _ _).abs.integrableOn
    (((flat_i S (fine γ R)).add (flat_i S (eta γ R))).integrableOn) (p.abs_diff)).trans
  simp only [Pi.add_apply]
  rw [integral_add (flat_i _ _).integrableOn (flat_i _ _).integrableOn]
  have h := setIntegral_mono_on (flat_i S (eta γ R)).integrableOn
    (integrableOn_const (C := 2*factor M γ R) isCompact_Icc.measure_lt_top.ne)
    (measurableSet_Icc (a := a) (b := b)) (fun t _ => p.thick t)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ab)] at h
  linarith [p.thin_int ab le]

theorem diff_cancel (a b : ℝ) :
    |∫ t in Icc a b, diff S γ R t| ≤ 6 * factor M γ R * eta γ R := by
  let r := fine γ R
  let h := eta γ R
  have he := p.pe
  have small : r ≤ h := p.small_le.trans (eta_lo p.g p.big)
  have e : |∫ t in Icc a b, diff S γ R t| ≤ mass S (a-h) (a+h) + mass S (b-h) (b+h) := by
    unfold diff
    rw [integral_sub (flat_i _ _).integrableOn (flat_i _ _).integrableOn,flat_set,flat_set,
      ← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (S.card:ℝ) by positivity),mass,mass,
      ← add_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun x _ => bump_gap p.small small a b x))) (by positivity)
  unfold h at e
  apply e.trans
  apply (add_le_add (p.mass_bound (by linarith)) (p.mass_bound (by linarith))).trans
  rw [← mul_add, mul_comm 6, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p.pf.le
  linarith [eta_lo p.g p.big]

end Spacing


def mid (γ R : ℝ) := R^(-γ/8)

def hit (r d : ℝ) := if |d| ≤ r then (1:ℝ) else 0

def loss (γ R d : ℝ) := hit R⁻¹ d / eta γ R + hit (mid γ R) d + mid γ R

theorem hit_nn (r d : ℝ) : 0 ≤ hit r d := by unfold hit; split <;> norm_num

theorem mid_pos (pr : 0 < R) (γ : ℝ) : 0 < mid γ R := Real.rpow_pos_of_pos pr _

theorem mid_sq (pr : 0 < R) (γ : ℝ) : mid γ R * mid γ R = eta γ R := by
  unfold mid eta
  rw [← Real.rpow_add pr]
  congr 1
  ring

theorem mid_lo (hr : 1 ≤ R) (g : γ ≤ 1/2) : R⁻¹ ≤ mid γ R := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

theorem loss_nn (pr : 0 < R) (γ d : ℝ) : 0 ≤ loss γ R d :=
  add_nonneg (add_nonneg (div_nonneg (hit_nn _ _) (eta_pos γ pr).le) (hit_nn _ _))
    (mid_pos pr γ).le

theorem Spacing.unit_diff (p : Spacing S M γ R) (d t : ℝ) :
    |∫ u in U, diff S γ R (t+(1+u)*d)| ≤ 103 * factor M γ R * loss γ R d := by
  have pm := mid_pos p.pr γ
  have pe := p.pe
  have pf := p.pf
  by_cases close : |d| ≤ R⁻¹
  · have bound (u : ℝ) := p.diff_sup (t+(1+u)*d)
    have m : Measurable (fun u => diff S γ R (t+(1+u)*d)) :=
      (diff_m _ _ _).comp (Continuous.measurable (by fun_prop))
    apply abs_integral_le_integral_abs.trans
    apply (setIntegral_mono_on (bounded_unit m bound).abs (unit_const _)
      measurableSet_Icc (fun u _ => bound u)).trans
    rw [unit_int,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [loss,hit,ite_eq_left close]
    linarith [hit_nn (mid γ R) d]
  have e := lt_of_not_ge close
  have pd := (inv_pos.mpr p.pr).trans e
  obtain ⟨a,b,h,eq⟩ := unit_change (diff S γ R) t (abs_pos.mp pd)
  rw [eq,abs_mul,abs_of_pos (inv_pos.mpr pd)]
  by_cases near : |d| ≤ mid γ R
  · have one : 1 ≤ loss γ R d := by
      unfold loss
      rw [show hit (mid γ R) d = 1 from ite_eq_left near]
      linarith [div_nonneg (hit_nn R⁻¹ d) pe.le]
    have aux := p.diff_interval (a := a) (b := b) (by linarith) (by linarith)
    rw [h] at aux
    apply (mul_le_mul_of_nonneg_left aux (inv_pos.mpr pd).le).trans
    rw [mul_comm (6 * _),inv_mul_cancel_left₀ pd.ne']
    exact le_trans (by linarith) (le_mul_of_one_le_right (by positivity) one)
  have le : mid γ R ≤ loss γ R d :=
    le_add_of_nonneg_left (add_nonneg (div_nonneg (hit_nn _ _) pe.le) (hit_nn _ _))
  apply (mul_le_mul_of_nonneg_left (p.diff_cancel a b) (inv_pos.mpr pd).le).trans
  rw [inv_mul_le_iff₀ pd,← mid_sq p.pr]
  calc
    _ = mid γ R * (6 * factor M γ R * mid γ R) := by ring
    _ ≤ _ := mul_le_mul (le_of_not_ge near)
      (mul_le_mul (by linarith) le pm.le (by positivity)) (by positivity) pd.le

end Net
end FeedbackProof
end
