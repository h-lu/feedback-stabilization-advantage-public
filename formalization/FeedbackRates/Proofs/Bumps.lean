module

public import FeedbackRates.Proofs.ShiftLoss

/-!
# Packing and normalized interval densities at two radii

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

variable {S : Finset ℝ} {r x a b : ℝ}

def bump (r x : ℝ) := (Icc (x-r) (x+r)).indicator (fun _ => (2*r)⁻¹)

theorem bump_m (r x : ℝ) : Measurable (bump r x) := measurable_const.indicator measurableSet_Icc

theorem bump_i (r x : ℝ) : Integrable (bump r x) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)

theorem bump_nn (pr : 0 < r) (x t : ℝ) : 0 ≤ bump r x t :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem bump_int (pr : 0 < r) (x : ℝ) : (∫ t, bump r x t) = 1 := by
  rw [bump,integral_indicator_const _ measurableSet_Icc,smul_eq_mul,Real.volume_real_Icc,
    show x+r-(x-r) = 2*r by ring,max_eq_left (by positivity),mul_inv_cancel₀ (by positivity)]

theorem bump_set (r x : ℝ) (H : Set ℝ) :
    (∫ t in H, bump r x t) = volume.real (H ∩ Icc (x-r) (x+r)) * (2*r)⁻¹ := by
  rw [bump,setIntegral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]

theorem bump_le (pr : 0 < r) (x : ℝ) (H : Set ℝ) :
    (∫ t in H, bump r x t) ≤ 1 :=
  (setIntegral_le_integral (bump_i _ _) (ae_of_all _ (bump_nn pr _))).trans_eq (bump_int pr x)

theorem bump_zero {t : ℝ} (h : r < |x-t|) : bump r x t = 0 := by
  apply Set.indicator_of_notMem
  intro m
  exact h.not_ge (abs_le.mpr ⟨by linarith [m.2],by linarith [m.1]⟩)

theorem bump_off (h : x ∉ Icc (a-r) (b+r)) : (∫ t in Icc a b, bump r x t) = 0 := by
  rw [bump_set,show Icc a b ∩ Icc (x-r) (x+r) = ∅ from Set.eq_empty_iff_forall_notMem.mpr
    (fun t ht => h ⟨by linarith [ht.1.1,ht.2.2],by linarith [ht.1.2,ht.2.1]⟩)]
  simp

theorem bump_on (pr : 0 < r) (h : x ∈ Icc (a+r) (b-r)) :
    (∫ t in Icc a b, bump r x t) = 1 := by
  have sub : Icc (x-r) (x+r) ⊆ Icc a b :=
    Icc_subset_Icc (by linarith [h.1]) (by linarith [h.2])
  rw [bump_set,inter_eq_right.mpr sub,Real.volume_real_Icc,show x+r-(x-r) = 2*r by ring,
    max_eq_left (by positivity),mul_inv_cancel₀ (by positivity)]

def flat (S : Finset ℝ) (r t : ℝ) := (∑ x ∈ S, bump r x t) / (S.card:ℝ)

theorem flat_i (S : Finset ℝ) (r : ℝ) : Integrable (flat S r) :=
  (integrable_finsetSum S (fun x _ => bump_i r x)).div_const _

theorem flat_m (S : Finset ℝ) (r : ℝ) : Measurable (flat S r) :=
  (Finset.measurable_fun_sum S (fun x _ => bump_m r x)).div_const _

theorem flat_nn (S : Finset ℝ) (pr : 0 < r) (t : ℝ) : 0 ≤ flat S r t :=
  div_nonneg (Finset.sum_nonneg fun x _ => bump_nn pr x t) (Nat.cast_nonneg _)

theorem flat_int (S : Finset ℝ) (pr : 0 < r) (p : 0 < (S.card:ℝ)) :
    (∫ t, flat S r t) = 1 := by
  unfold flat
  rw [integral_div,integral_finsetSum S (fun x _ => bump_i r x)]
  simp [bump_int pr,p.ne']

theorem flat_set (S : Finset ℝ) (r : ℝ) (H : Set ℝ) :
    (∫ t in H, flat S r t) = (∑ x ∈ S, ∫ t in H, bump r x t) / (S.card:ℝ) := by
  unfold flat
  rw [integral_div,integral_finsetSum S (fun x _ => (bump_i r x).integrableOn)]

theorem pack (p : 0 < r) (ab : a ≤ b)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x-y|)
    (sub : ∀ x ∈ S, x ∈ Icc a b) :
    (S.card:ℝ) * r ≤ b-a+r := by
  let I (x : ℝ) := Ioc x (x+r)
  have dis : (↑S : Set ℝ).PairwiseDisjoint I := by
    intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro t u v
    exact (sep x hx y hy ne).not_gt (abs_lt.mpr
      ⟨by linarith [u.2,v.1],by linarith [u.1,v.2]⟩)
  have h : (⋃ x ∈ S, I x) ⊆ Icc a (b+r) := by
    intro t ht
    obtain ⟨x,hx,g⟩ := mem_iUnion₂.mp ht
    exact ⟨(sub x hx).1.trans g.1.le,g.2.trans (by linarith [(sub x hx).2])⟩
  have v := measureReal_mono (μ := volume) h isCompact_Icc.measure_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_ne_top_of_subset Ioc_subset_Icc_self isCompact_Icc.measure_lt_top.ne),
    Real.volume_real_Icc,max_eq_left (by linarith)] at v
  rw [show b-a+r = b+r-a by ring]
  simpa [I,Real.volume_real_Ioc,max_eq_left p.le] using v


structure Spacing (S : Finset ℝ) (M γ R : ℝ) : Prop where
  param : 2 ≤ M
  pg : 0 < γ
  g : γ ≤ 1/2
  big : 1 ≤ R
  sub : ∀ x ∈ S, x ∈ Icc (-M) M
  card : R ^ (1-delta γ) ≤ (S.card:ℝ)
  sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/(M*R) ≤ |x-y|

def mass (S : Finset ℝ) (a b : ℝ) :=
  (∑ x ∈ S, if x ∈ Icc a b then (1:ℝ) else 0) / (S.card:ℝ)

def factor (M γ R : ℝ) := M * R^delta γ

namespace Spacing
variable (p : Spacing S M γ R)
include p

theorem pm : 0 < M := by linarith [p.param]
theorem pr : 0 < R := zero_lt_one.trans_le p.big
theorem ps : 0 < (S.card:ℝ) := (Real.rpow_pos_of_pos p.pr _).trans_le p.card
theorem pf : 0 < factor M γ R := mul_pos p.pm (Real.rpow_pos_of_pos p.pr _)
theorem pe : 0 < eta γ R := eta_pos _ p.pr
theorem pe₁ : eta γ R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos p.big (by linarith [p.pg])
theorem small : 0 < fine γ R := (fine_bounds p.big _).1
theorem small_le : fine γ R ≤ R⁻¹ := by
  have pr := p.pr
  rw [fine,← one_div,div_le_div_iff₀ (by positivity) pr]
  nlinarith [p.pe₁]

theorem mass_bound (ab : a ≤ b) :
    mass S a b ≤ factor M γ R * (b-a + R⁻¹) := by
  have pm := p.pm
  have pr := p.pr
  have pd := Real.rpow_pos_of_pos pr (delta γ)
  have q := pack (S := S.filter (· ∈ Icc a b)) (by positivity : 0 < 1/(M*R)) ab
    (fun _ hx _ hy => p.sep _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  rw [mass,Finset.sum_boole]
  apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) p.card)
  rw [Real.rpow_sub pr,Real.rpow_one,factor]
  have m : 1 ≤ M := by linarith [p.param]
  field_simp at q ⊢
  linarith

theorem point_bound (hr : 0 < r) (t : ℝ) :
    flat S r t ≤ factor M γ R * (2*r + R⁻¹) * (2*r)⁻¹ := by
  have b : flat S r t ≤ mass S (t-r) (t+r) * (2*r)⁻¹ := by
    rw [flat,mass,div_mul_eq_mul_div,Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro x _
    split
    · rw [one_mul]
      by_cases e : t ∈ Icc (x-r) (x+r)
      · exact (Set.indicator_of_mem e _).le
      rw [bump,Set.indicator_of_notMem e]; positivity
    rename_i h
    have e : r < |x-t| := lt_of_not_ge fun g =>
      h ⟨by linarith [(abs_le.mp g).1],by linarith [(abs_le.mp g).2]⟩
    rw [bump_zero e,zero_mul]
  exact b.trans (mul_le_mul_of_nonneg_right
    ((p.mass_bound (show t-r ≤ t+r by linarith)).trans_eq (by ring)) (by positivity))

theorem thin (t : ℝ) :
    flat S (fine γ R) t ≤ 101 * factor M γ R / eta γ R := by
  have hp := p.pf
  have pr := p.pr
  have pe := p.pe
  apply (p.point_bound p.small t).trans
  unfold fine
  field_simp
  linarith [p.pe₁]

theorem thick (t : ℝ) : flat S (eta γ R) t ≤ 2 * factor M γ R := by
  have hp := p.pf
  have pe := p.pe
  apply (p.point_bound p.pe t).trans
  field_simp
  rw [one_div]
  linarith [eta_lo p.g p.big]

theorem thin_int (ab : a ≤ b) (le : R⁻¹ ≤ b-a) :
    (∫ t in Icc a b, flat S (fine γ R) t) ≤ 4 * factor M γ R * (b-a) := by
  let r := fine γ R
  have pr : 0 < r := p.small
  have c : (∫ t in Icc a b, flat S r t) ≤ mass S (a-r) (b+r) := by
    rw [flat_set,mass]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro x _
    split
    · exact bump_le pr _ _
    rename_i h
    exact (bump_off h).le
  apply (c.trans (p.mass_bound (by linarith))).trans
  rw [mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by unfold r; linarith [p.small_le]) p.pf.le

end Spacing

end Net
end FeedbackProof
end
