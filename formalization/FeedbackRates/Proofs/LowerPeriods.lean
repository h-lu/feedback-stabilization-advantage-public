module

public import FeedbackRates.Proofs.SideControl
public import FeedbackRates.Proofs.KnotContinuity
public import FeedbackRates.Proofs.Dilation

/-!
# Periodic slopes approaching from below with multiplier tending to one

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

theorem lower_integers (h : 0 < x) : ∃ P Q : ℕ → ℕ,
    Tendsto Q atTop atTop ∧ (∀ n, (P n:ℝ) ≤ Q n*x) ∧
    Tendsto (fun n => (P n:ℝ)-Q n*x) atTop (𝓝 0) := by
  by_cases g : Irrational x
  · let e (n : ℕ) := 1/((n:ℝ)+1)
    have d : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have p (n) : 0 < e n := by unfold e; positivity
    choose P Q l v using fun n => dense_steps (a := (1:ℝ)) zero_lt_one h
      (by simpa) (-(e n)) (p n) n
    refine ⟨P,Q,tendsto_atTop_mono l tendsto_id,fun n => by
      linarith [(abs_lt.mp (v n)).2],?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => -(2*e n)) atTop (𝓝 0) by simpa using (d.const_mul 2).neg)
      tendsto_const_nhds
    · intro n; linarith [(abs_lt.mp (v n)).1]
    intro n; linarith [(abs_lt.mp (v n)).2]
  obtain ⟨p,q,_,hq,l⟩ := positive_rat h g
  have f (n : ℕ) : ((n*q:ℕ):ℝ)*x = ((n*p:ℕ):ℝ) := by
    push_cast; rw [mul_assoc,l]
  refine ⟨fun n => n*p,fun n => n*q,
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hq) tendsto_id,fun n => (f n).ge,?_⟩
  simp only [f,sub_self]; exact tendsto_const_nhds

structure Approx (a b r s : ℝ) (P Q : ℕ → ℕ) (B : ℕ → ℝ) : Prop where
  ok : seriesData a b r s
  np : Tendsto P atTop atTop
  nq : Tendsto Q atTop atTop
  nb : Tendsto B atTop (𝓝 b)
  unit : Tendsto (fun n => a^(P n)*b^(Q n)) atTop (𝓝 1)
  agree : ∀ᶠ n in atTop, 0 < P n ∧ 0 < Q n ∧ b ≤ B n ∧
    seriesData a (B n) r s ∧ (Q n:ℝ)*nu a (B n) = P n

theorem approx (h : seriesData a b r s) : ∃ P Q B, Approx a b r s P Q B := by
  obtain ⟨P,Q,t,g,u⟩ := lower_integers h.freq
  have tq : Tendsto (fun n => (Q n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp t
  have tp : Tendsto (fun n => (P n:ℝ)) atTop atTop := by
    simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right] using
      (tq.atTop_mul_const h.freq).atTop_add u
  have pt : Tendsto P atTop atTop := tendsto_atTop.mpr fun k => by
    simpa using tp.eventually (eventually_ge_atTop (k:ℝ))
  let f (n : ℕ) := (P n:ℝ)/Q n
  have qp : ∀ᶠ n in atTop, (0:ℝ) < Q n := tq.eventually (eventually_gt_atTop 0)
  have l : Tendsto f atTop (𝓝 (nu a b)) := by
    have w := (u.div_atTop tq).add_const (nu a b)
    rw [zero_add] at w
    apply w.congr'
    filter_upwards [qp] with n ne
    simp [f,sub_div,mul_div_cancel_left₀ _ ne.ne']
  let B (n : ℕ) := (a ^ f n)⁻¹
  have m : Tendsto B atTop (𝓝 b) := by
    have y := (l.const_mul (log a)).rexp
    simp only [← Real.rpow_def_of_pos h.pa,h.ratio] at y
    simpa only [inv_inv] using y.inv₀ (inv_ne_zero h.pb.ne')
  refine ⟨P,Q,B,h,pt,t,m,?_,?_⟩
  · have y := (u.const_mul (log a)).rexp
    rw [mul_zero,Real.exp_zero] at y
    apply y.congr'
    filter_upwards with n
    rw [← Real.rpow_def_of_pos h.pa,Real.rpow_sub h.pa,h.power,Real.rpow_natCast,div_inv_eq_mul]
  filter_upwards [pt.eventually (eventually_gt_atTop 0),t.eventually (eventually_gt_atTop 0),
    near h m,qp] with n p q a' lq
  have e : nu a (B n) = f n := by
    apply (Real.rpow_right_inj h.pa h.a1.ne').mp
    rw [a'.ratio]; simp [B]
  refine ⟨p,q,?_,a',by rw [e]; exact mul_div_cancel₀ _ lq.ne'⟩
  have t' : f n ≤ nu a b := (div_le_iff₀' lq).mpr (g _)
  have e' := Real.rpow_le_rpow_of_exponent_le h.a1.le t'
  rw [h.ratio] at e'
  simpa only [B,one_div,inv_inv] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos h.pa _) e'

end Mech
end FeedbackProof
end
