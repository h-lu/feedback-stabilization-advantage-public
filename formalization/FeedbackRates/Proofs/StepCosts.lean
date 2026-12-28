module

public import FeedbackRates.Proofs.Overlap
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scale and length of a word at one ordinary or exceptional level

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {K : ℕ} {R D s a θ γ : ℝ}

def realizes (m K : ℕ) (R s t L : ℝ) (Z : Set ℝ) :=
  ∀ z ∈ Z, ∃ w : Word m, (w.length:ℝ) ≤ L ∧ ∀ x, s * act K w x = t/R*x + z

theorem realizes.mono {t L L' : ℝ} {Z : Set ℝ} (h : realizes m K R s t L Z)
    (b : L ≤ L') : realizes m K R s t L' Z := by
  intro z hz
  obtain ⟨w,l,bw⟩ := h z hz
  exact ⟨w,l.trans b,bw⟩

theorem ordinary_word (hm : 2 ≤ m) (hk : admissibleK m K) (hR : 1 ≤ R)
    (hs : s ∈ Icc 1 D) (ub : (((m:ℝ)/K)^2)⁻¹ ≤ D) :
    ∃ t ∈ Icc 1 D, realizes m K R s t
      (Real.log R / Real.log ((K:ℝ)/m) + Real.log D / Real.log ((K:ℝ)/m)) {0} := by
  obtain ⟨mp,k,_,bp,hb⟩ := affine_params hm hk
  let b := (m:ℝ)/K
  have pr := zero_lt_one.trans_le hR
  have ps := zero_lt_one.trans_le hs.1
  have h := one_le_mul_of_one_le_of_one_le hR hs.1
  have q : b^2 < 1 := pow_lt_one₀ bp.le hb (by decide)
  obtain ⟨low,hi⟩ := level_bound (pow_pos bp 2) q h 1
  let r := depth (b^2) (R*s) 1
  refine ⟨_,⟨low,hi.le.trans ub⟩,?_⟩
  rintro _ rfl
  refine ⟨List.replicate (2*r) (lo hm),?_,fun x => ?_⟩
  · have f : 0 < Real.log ((K:ℝ)/m) := Real.log_pos ((one_lt_div (zero_lt_one.trans mp)).mpr k)
    have e := depth_le (pow_pos bp 2) q h 1
    change (r:ℝ) ≤ (1:ℕ)*Real.log (R*s)/Real.log (1/(((m:ℝ)/K)^2)) at e
    rw [one_div,← inv_pow,inv_div,Real.log_pow,Real.log_mul pr.ne' ps.ne'] at e
    push_cast at e
    rw [le_div_iff₀ (by positivity)] at e
    rw [List.length_replicate,← add_div,le_div_iff₀ f]
    push_cast
    linarith [Real.log_le_log ps hs.2]
  change s * act K _ x = levelScale (b^2) (R*s) 1/R*x + 0
  rw [act_low_pow,(even_two_mul _).neg_pow,pow_mul,levelScale,pow_one]
  rw [add_zero]
  unfold r b
  field_simp

theorem small_dilation (h : 0 < θ) (lt : θ < 1) (hr : 1 ≤ R) :
    ∃ l : ℕ, θ ≤ R^3 * θ^l ∧ R^3 * θ^l ≤ 1 ∧
      (l:ℝ) ≤ 3*Real.log R / Real.log (1/θ) + 1 := by
  let n := depth θ (R^3) 1
  obtain ⟨low,high⟩ := level_bound h lt (one_le_pow₀ hr (n := 3)) 1
  simp only [levelScale,pow_one] at low high
  refine ⟨n+1,?_,?_,?_⟩
  · rw [pow_succ θ,← mul_assoc]
    exact le_mul_of_one_le_left h.le low
  · rw [pow_succ θ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right high.le h.le).trans_eq (inv_mul_cancel₀ h.ne')
  have e := depth_le h lt (one_le_pow₀ hr (n := 3)) 1
  rw [Nat.cast_add,Nat.cast_one]
  rw [Real.log_pow,Nat.cast_one,one_mul] at e
  push_cast at e
  exact add_le_add_left e _

theorem correction_power (ha : 1 < a) (p : 0 < s) (u : s ≤ 1) :
    ∃ z : ℕ, 1 ≤ s*a^z ∧ s*a^z ≤ a ∧
      (z:ℝ) ≤ Real.log s⁻¹ / Real.log a + 1 := by
  obtain ⟨n,hn,lt⟩ := exists_nat_pow_near ((one_le_inv₀ p).mpr u) ha
  have pa := zero_lt_one.trans ha
  refine ⟨n+1,?_,?_,?_⟩
  · exact (inv_le_iff_one_le_mul₀' p).mp lt.le
  · rw [pow_succ,← mul_assoc]
    exact mul_le_of_le_one_left pa.le ((mul_le_mul_of_nonneg_left hn p.le).trans_eq
      (mul_inv_cancel₀ p.ne'))
  rw [Nat.cast_add,Nat.cast_one,add_le_add_iff_right,le_div_iff₀ (Real.log_pos ha),← Real.log_pow]
  exact Real.log_le_log (pow_pos pa _) hn

theorem eta_small (pg : 0 < γ) : Tendsto (eta γ) atTop (𝓝 0) := by
  unfold eta
  simpa only [neg_div] using tendsto_rpow_neg_atTop (by positivity : 0 < γ/4)

theorem eta_lo (g : γ ≤ 1/2) (h : 1 ≤ R) : R⁻¹ ≤ eta γ R := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h (by linarith)

theorem eta_pos (γ : ℝ) (hr : 0 < R) : 0 < eta γ R := Real.rpow_pos_of_pos hr _


theorem reset_plan (p : 0 < θ) (lt : θ < 1) (ha : 1 < a) (L : ℕ) :
    ∃ C : ℝ, ∀ R s : ℝ, 1 ≤ Real.log R → 1 ≤ R → 1 ≤ s → s ≤ R →
      ∃ l z : ℕ, R^3*θ^l ≤ 1 ∧
        R*s*θ^l*a^z ∈ Icc 1 a ∧ ((z+l*L:ℕ):ℝ) ≤ C * Real.log R := by
  have pt := Real.log_pos ((one_lt_div p).mpr lt)
  have pa := Real.log_pos ha
  let B := Real.log (1/θ)
  refine ⟨((2+B)/Real.log a+1) + (3/B+1)*L,?_⟩
  intro R s lr hr h1 h2
  have pr := zero_lt_one.trans_le hr
  have ps := zero_lt_one.trans_le h1
  obtain ⟨l,b,u,len⟩ := small_dilation p lt hr
  have e : R*s*θ^l ≤ 1 := by
    apply le_trans _ u
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ hr (by decide : (2:ℕ) ≤ 3)]) (by positivity)
  obtain ⟨z,f,g,d⟩ := correction_power ha (by positivity) e
  have q : Real.log ((R*s*θ^l)⁻¹) ≤ 2 * Real.log R + B := by
    have w := Real.log_le_log p b
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow R] at w
    rw [Real.log_inv,Real.log_mul (by positivity) (by positivity),
      Real.log_mul pr.ne' ps.ne',show B = -Real.log θ by unfold B; rw [one_div,Real.log_inv]]
    push_cast at w
    linarith [Real.log_nonneg h1]
  have zl : (z:ℝ) ≤ ((2+B)/Real.log a+1) * Real.log R := by
    apply d.trans
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add (div_le_div_of_nonneg_right (q.trans
      (by nlinarith [show 0 < B from pt])) pa.le) lr
  have ll : (l:ℝ) ≤ (3/B+1) * Real.log R := by
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact len.trans (add_le_add le_rfl lr)
  refine ⟨l,z,u,⟨f,g⟩,?_⟩
  push_cast
  rw [add_mul,mul_right_comm (3/B+1)]
  exact add_le_add zl (mul_le_mul_of_nonneg_right ll (Nat.cast_nonneg _))

theorem reset_error {y : ℝ} {l : ℕ} (g : γ ≤ 1/2) (pr : 1 ≤ R) (p : 0 < θ)
    (b : R^3*θ^l ≤ 1) (u : 50*s*y ≤ R) :
    s*θ^l*y ≤ eta γ R/(50*R) := by
  have hp := zero_lt_one.trans_le pr
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (eta_lo g pr)
  rw [← one_div,le_div_iff₀ hp]
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ θ^l * R^2 by positivity)]) b

theorem reset_shift {z : ℕ} (hr : 1 ≤ R) (ha : 1 < a) (ps : 0 < s)
    (b : R*s*a^z ≤ a) :
    s*(a^z-1)/(a-1) ∈ Icc 0 (a/(a-1)) := by
  have p := sub_pos.mpr ha
  have t := sub_nonneg.mpr (one_le_pow₀ ha.le (n := z))
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ p.le⟩
  have e := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ps.le hr)
    (pow_nonneg (zero_le_one.trans ha.le) z)
  linarith

end FeedbackProof
end
