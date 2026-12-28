module

public import FeedbackRates.Proofs.Preimages

/-!
# Arbitrarily large admissible parameters and separated preimages

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

theorem admissible_large (hm : 2 ≤ m) (N : ℕ) :
    ∃ K ≥ N, admissibleK m K := by
  refine ⟨m*(m+N) + 1,by nlinarith,by nlinarith,
    (Nat.coprime_mul_left_add_left 1 m _).mpr (by simp)⟩

theorem contraction_limit (hm : 2 ≤ m) : Tendsto (contraction m) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have t : Tendsto (fun n : ℕ => (n:ℝ)^3) atTop atTop :=
      (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
    apply ((tendsto_const_nhds (x := (m:ℝ)^5)).div_atTop t).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold contraction
    field_simp
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mem_Ioi]
  unfold contraction
  positivity

theorem logq_limit (hm : 2 ≤ m) :
    Tendsto (fun K => Real.log (1 / contraction m K)) atTop atTop := by
  simpa only [Function.comp_def,one_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (contraction_limit hm))

theorem exponent_limit (hm : 2 ≤ m) :
    Tendsto (exponent m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (logq_limit hm)

theorem delta_limit (hm : 2 ≤ m) :
    Tendsto (fun K => delta (exponent m K)) atTop (𝓝 0) := by
  simpa only [delta,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] using
    ((exponent_limit hm).pow 2).div_const 1000

theorem multiple_ge {h : ℕ} (p : 0 < h) (N : ℕ) : ∃ n > N, h ∣ n :=
  ⟨h*(N+1),by nlinarith,dvd_mul_right _ _⟩

theorem prove_preimageGrowth :
  ∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ →
    ∃ (K : ℕ) (c : ℝ), admissibleK m K ∧ 0 < c ∧
      ∀ N : ℕ, ∃ n > N, ∃ X : Finset ℝ, (m : ℝ)^((1-δ)*n) ≤ (X.card : ℝ) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → c * ((m : ℝ)^n)⁻¹ ≤ |x-y|) ∧
        ∀ x ∈ X, ∃ w : Word m, w.length = n ∧ ∀ t, act K w t = (m : ℝ)^n * (t-x) := by
  intro m hm ε pe
  have small := (tendsto_nhdsWithin_iff.mp (contraction_limit hm)).1.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (small.and ((delta_limit hm).eventually_lt_const pe))
  obtain ⟨K,hK,hk⟩ := admissible_large hm N
  obtain ⟨q,lt⟩ := hN K hK
  obtain ⟨⟨h,bh⟩,b⟩ := prove_manyPreimages m K hm hk q
  have pm := (affine_params hm hk).1
  have pk := pm.trans (affine_params hm hk).2.1
  refine ⟨K,((K:ℝ)^h)⁻¹,hk,by positivity, fun l => ?_⟩
  obtain ⟨n,ln,dvd⟩ := multiple_ge bh.1 l
  obtain ⟨⟨fin,_,cnt,sep⟩,good⟩ := b h bh n (by omega) dvd
  refine ⟨n,ln,fin.toFinset,?_,?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ fin]
    apply le_trans _ cnt
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le pm.le
      (mul_le_mul_of_nonneg_right (sub_le_sub_left lt.le _) (Nat.cast_nonneg _))
  · intro x hx y hy ne
    have b := sep _ (fin.mem_toFinset.mp hx) _ (fin.mem_toFinset.mp hy) ne
    simp only [one_div,mul_inv] at b
    exact b
  exact fun x hx => good x (fin.mem_toFinset.mp hx)

end FeedbackProof
end
