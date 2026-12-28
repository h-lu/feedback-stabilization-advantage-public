module

public import FeedbackRates.Proofs.Compression

/-!
# Growth of product classes and the strict volume estimate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d} {r a h M : ℝ}

theorem two_products {l u v z B K D : ℝ} (pl : 0 < l) (pu : 0 < u) (pk : 0 < K)
    (pv : 0 ≤ v) (hd : 1 ≤ D) (bu : u ≤ B*z) (bv : u*v ≤ B*z^2)
    (c : l ≤ K*(u/l)^D*v) : l ≤ K*(B*z/l)^D*z := by
  have split (x y : ℝ) (px : 0 < x) :
      K*(x/l)^D*y = K*((x/l)^(D-1)*(x*y/l)) := by
    rw [Real.rpow_sub_one (div_pos px pl).ne']
    field_simp
  rw [split u v pu] at c
  rw [split (B*z) z (pu.trans_le bu)]
  apply c.trans
  apply mul_le_mul_of_nonneg_left _ pk.le
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right bu pl.le)
    (sub_nonneg.mpr hd)) (div_le_div_of_nonneg_right (by nlinarith only [bv]) pl.le)
    (by positivity) (Real.rpow_nonneg (div_pos (pu.trans_le bu) pl).le _)

variable [NeZero m] [NeZero d]

theorem volume_intermediate (hd : 2 ≤ d) (p : 0 < L A)
    (hc : Tendsto (fun n => root n (classes A n)) atTop (𝓝 h))
    (hm : Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M)) (hM : L A ≤ M) :
    L A ≤ h * F A ∧ ∀ r a : ℝ, F A < r → r < L A → M < a →
      L A ≤ (h * F A / L A)^powerLoss (L A) r a * F A := by
  obtain ⟨C,hC,b⟩ := slab_products hd p
  let H := fun n => C * (classes A n : ℝ)
  let Z := ballRadius A eucl
  have zn : ∀ n, 0 ≤ Z n := ball_nn A eucl_norm
  have hh : ∀ n, 0 < H n := fun n => mul_pos hC (by exact_mod_cast class_pos A n)
  have f := (F_limit A eucl_norm).1
  have lim : Tendsto (fun n => root n (H n * Z n)) atTop (𝓝 (h * F A)) := by
    have t := ((const_root hC).mul hc).mul f
    rw [one_mul] at t
    apply t.congr'
    filter_upwards with n
    rw [root_mul (hh n).le (zn n)]
    unfold H
    rw [root_mul hC.le (Nat.cast_nonneg _)]
  constructor
  · apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨w,hw,bu,-⟩ := b n (Z n) le_rfl
    have lb := L_pow A eucl_norm w
    rw [hw] at lb
    exact (le_root (mul_nonneg (hh n).le (zn n)) p.le hn).mpr (lb.trans bu)
  intro r a fr rl ma
  obtain ⟨K,hK,c⟩ := compression p hm hM fr rl ma
  let D := powerLoss (L A) r a
  have d1 : 1 ≤ D := powerLoss_ge _ _ _
  have t := ((const_root hK).mul ((lim.div_const (L A)).rpow_const
    (p := D) (Or.inr (zero_le_one.trans d1)))).mul f
  rw [one_mul] at t
  apply ge_of_tendsto t
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨w,hw,bu,bv⟩ := b n (Z n) le_rfl
  have lb := L_pow A eucl_norm w
  have up := c w
  rw [hw] at lb up
  have e : L A ^ n ≤ K * (H n * Z n / L A ^ n)^D * Z n :=
    two_products (pow_pos p n) ((pow_pos p n).trans_le lb) hK (second_nn _) d1 bu bv up
  have u := root_le_root (pow_nonneg p.le _) e n
  have hnz := mul_nonneg (hh n).le (zn n)
  rw [root_mul (by positivity) (zn n), root_mul hK.le (by positivity),
    root_rpow (by positivity), root_div hnz (by positivity), root_pow p.le hn] at u
  exact u


theorem volume_strict {l f : ℝ} (pf : 0 < f) (fl : f < l) (plM : l ≤ M) (ph : 0 < h)
    (b : ∀ r a : ℝ, f < r → r < l → M < a → l ≤ (h * f / l)^powerLoss l r a * f) :
    l / f ≤ h ^ (powerLoss l f M / (1 + powerLoss l f M)) := by
  have pl := pf.trans fl
  have pm := pl.trans_le plM
  have px := Real.log_pos ((one_lt_div pf).mpr fl)
  have lim : l ≤ (h * f / l)^powerLoss l f M * f := by
    have e : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have tf := e.const_add f
    have tm := e.const_add M
    rw [add_zero] at tf tm
    have td := (tendsto_const_nhds (x := (1:ℝ))).max
      (((tm.div_const l).log (by positivity)).div
        ((tendsto_const_nhds.div tf pf.ne').log (div_pos pl pf).ne') px.ne')
    apply ge_of_tendsto (((tendsto_const_nhds (x := h*f/l)).rpow td
      (Or.inl (by positivity))).mul_const f)
    filter_upwards [eventually_mem_nhdsWithin,tf.eventually_lt_const fl] with x xp lt
    exact b (f+x) (M+x) (lt_add_of_pos_right _ xp) lt (lt_add_of_pos_right _ xp)
  let D := powerLoss l f M
  have pd := zero_lt_one.trans_le (powerLoss_ge l f M)
  have aux := Real.log_le_log pl lim
  rw [Real.log_mul (by positivity) pf.ne',Real.log_rpow (by positivity),
    Real.log_div (by positivity) pl.ne',Real.log_mul ph.ne' pf.ne'] at aux
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow ph,
    Real.log_div pl.ne' pf.ne',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem prove_volumeBound :
  ∀ (m d : ℕ), 0 < m → 2 ≤ d → ∀ A : Family m d, 0 < L A →
    ∃ h M : ℝ, Tendsto (fun n => root n (classes A n)) atTop (𝓝 h) ∧
      Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) ∧
      1 ≤ h ∧ h ≤ m ∧ L A ≤ M ∧ L A / h ≤ F A ∧
      (F A < L A →
        let D := max 1 (Real.log (M / L A) / Real.log (L A / F A))
        L A / F A ≤ h ^ (D / (1 + D)) ∧ 1 < h) := by
  intro m d hm hd A p
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨by omega⟩
  obtain ⟨h,hc,h1,h2⟩ := class_limit A
  obtain ⟨M,tM,ml⟩ := maxOp_limit A
  have ph := zero_lt_one.trans_le h1
  obtain ⟨lb,b⟩ := volume_intermediate hd p hc tM ml
  have coarse := (div_le_iff₀ ph).mpr (lb.trans_eq (mul_comm h _))
  have pf := (div_pos p ph).trans_le coarse
  refine ⟨h,M,hc,tM,h1,h2,ml,coarse,fun fl => ⟨volume_strict pf fl ml ph b,?_⟩⟩
  exact (lt_mul_iff_one_lt_left pf).mp (fl.trans_le lb)

end FeedbackProof
end
