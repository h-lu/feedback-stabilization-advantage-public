module

public import FeedbackRates.Proofs.RunMeans

/-!
# Polynomial and geometric estimates uniform along lower approximations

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

variable {P Q : ℕ → ℕ} {B : ℕ → ℝ}

theorem cap_lt (h : seriesData a b r s) (l : r < a) (m : s < 1) :
    cap a b r s < 1 := by
  rcases le_total r 1 with e|e
  · simp [cap,max_eq_left e,max_lt_iff,m,h.b1]
  rw [cap,max_eq_right e,max_mul_of_nonneg _ _ (Real.rpow_pos_of_pos h.pr _).le,max_lt_iff]
  refine ⟨h.decay,?_⟩
  have w := Real.rpow_lt_rpow h.pr.le l h.freq
  rw [h.ratio] at w
  exact (mul_lt_mul_of_pos_left w h.pb).trans_eq (mul_inv_cancel₀ h.pb.ne')

theorem cap_nn (h : seriesData a b r s) : 0 ≤ cap a b r s :=
  mul_nonneg (h.ps.le.trans (le_max_left _ _)) (Real.rpow_nonneg
    (zero_le_one.trans (le_max_left _ _)) _)

theorem vanish {C : ℕ → ℝ} {L : ℝ} (h : Tendsto C atTop (𝓝 L)) (m : L < 1)
    (nn : ∀ᶠ n in atTop, 0 ≤ C n) (q : Tendsto Q atTop atTop) (k : ℕ) :
    Tendsto (fun n => (Q n:ℝ)^k * C n ^ Q n) atTop (𝓝 0) := by
  obtain ⟨R,a,b⟩ := exists_between m
  have p := (ge_of_tendsto h nn).trans a.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_pow_const_mul_const_pow_of_lt_one k p b).comp q)
  · filter_upwards [nn] with n e
    positivity
  filter_upwards [nn,h.eventually (gt_mem_nhds a)] with n e g
  dsimp
  gcongr

namespace Approx
variable (t : Approx a b r s P Q B)
include t

theorem ep : ∀ᶠ n in atTop, Spin a (B n) r s (P n) (Q n) (singleRun (P n) (Q n)) := by
  filter_upwards [t.agree] with n e
  exact ⟨e.2.2.2.1,single_cycle _ e.2.1,e.2.2.2.2⟩

theorem middle : Tendsto (fun n => s^Q n * r^P n) atTop (𝓝 0) := by
  have h := t.ok
  have nn : ∀ᶠ n in atTop, 0 ≤ s*r^nu a (B n) := by
    filter_upwards [t.ep] with n e
    exact e.ok.prod_pos.le
  apply (vanish (rate_lim h t.nb) h.decay nn t.nq 0).congr'
  filter_upwards [t.ep] with n e
  rw [pow_zero,one_mul,mul_pow,← Real.rpow_mul_natCast h.pr.le,mul_comm (nu _ _),e.freq,
    Real.rpow_natCast]

theorem limit_cap : Tendsto (fun n => cap a (B n) r s) atTop (𝓝 (cap a b r s)) := by
  have p : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  simp only [cap,Real.rpow_def_of_pos p]
  exact ((tendsto_const_nhds.max t.nb)).mul (((nu_lim t.ok t.nb).const_mul _).rexp)

theorem poly {C : ℕ → ℝ} {L : ℝ} (h : Tendsto C atTop (𝓝 L)) (m : L < 1)
    (nn : ∀ᶠ n in atTop, 0 ≤ C n) (k : ℕ) :
    Tendsto (fun n => (Q n:ℝ)^k * (P n + (2:ℝ)) * C n ^ Q n) atTop (𝓝 0) := by
  have v₀ := vanish h m nn t.nq k
  have v₁ := vanish h m nn t.nq (k+1)
  have li := (v₁.mul (nu_lim t.ok t.nb)).add (v₀.mul_const 2)
  simp only [zero_mul,add_zero] at li
  apply li.congr'
  filter_upwards [t.ep] with n e
  rw [← e.freq,pow_succ]; ring

theorem r_one (m : s < 1) :
    Tendsto (fun n => s^Q n * (if r = 1 then (P n:ℝ) else 0)) atTop (𝓝 0) := by
  have ps := t.ok.ps
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (t.poly tendsto_const_nhds m (Eventually.of_forall fun _ => ps.le) 0)
  · filter_upwards with n
    split <;> positivity
  filter_upwards with n
  rw [pow_zero,one_mul,mul_comm (s^Q n)]
  apply mul_le_mul_of_nonneg_right _ (pow_pos ps _).le
  split <;> linarith [Nat.cast_nonneg (α := ℝ) (P n)]

end Approx

end Mech
end FeedbackProof
end
