module

public import FeedbackRates.Proofs.LiftUpper

/-!
# Rate squeeze on the whole determinant-normalization segment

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

open Real (log)
def large (m : ℕ) := atTop ⊓ Filter.principal {K | admissibleK m K}
def tilt (m K : ℕ) := log m / log K

theorem along {g : ℕ → ℝ} {a : ℝ} :
    alongK m g a ↔ Tendsto g (large m) (𝓝 a) := by
  simp only [alongK,Metric.tendsto_nhds,large,eventually_inf_principal,eventually_atTop,
    mem_ofPred_eq,Real.dist_eq]

theorem large_ok : ∀ᶠ K in large m, admissibleK m K :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem large_ne (hm : 2 ≤ m) : (large m).NeBot := by
  rw [Filter.neBot_iff,Ne,← Filter.eventually_false_iff_eq_bot,large,eventually_inf_principal,eventually_atTop]
  rintro ⟨N,h⟩
  obtain ⟨K,hK,hk⟩ := admissible_large hm N
  exact h K hK hk

theorem tilt_bounds (hm : 2 ≤ m) (hk : admissibleK m K) :
    0 < tilt m K ∧ tilt m K < 1/2 := by
  have p := (affine_params hm hk).1
  have pk := p.trans (affine_params hm hk).2.1
  have b := Real.log_lt_log (by positivity : 0 < (m:ℝ)^2)
    (show (m:ℝ)^2 < K by exact_mod_cast hk.1)
  rw [Real.log_pow] at b
  push_cast at b
  exact ⟨div_pos (Real.log_pos p) (Real.log_pos pk),
    (div_lt_iff₀ (Real.log_pos pk)).mpr (by linarith)⟩

theorem tilt_limit (m : ℕ) : Tendsto (tilt m) (large m) (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left)

theorem overhead_limit (hm : 2 ≤ m) : Tendsto (Steer.overhead m) (large m) (𝓝 0) := by
  obtain ⟨C,K₀,_,spec⟩ := Steer.uniform hm
  have l : Tendsto (fun K : ℕ => log K) (large m) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left
  have z : Tendsto (fun K : ℕ => C*log (log K)/log K) (large m) (𝓝 0) := by
    simpa only [Function.comp_def,id,← mul_div_assoc,mul_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp l).const_mul C
  have e : ∀ᶠ K in large m, 0 ≤ Steer.overhead m K ∧
      Steer.overhead m K ≤ C*log (log K)/log K := by
    filter_upwards [large_ok,(eventually_ge_atTop K₀).filter_mono (show large m ≤ atTop from inf_le_left)]
      with K hk hK
    exact ⟨(spec K hK hk).1,(spec K hK hk).2.1⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)

theorem dominant (hm : 2 ≤ m) (hk : admissibleK m K) (hp : p ∈ Icc (tilt m K) 1) (hu : 0 ≤ u) :
    ((m:ℝ)/K)^p ≤ (m:ℝ)^(-(1-p)/(1+u)) := by
  obtain ⟨p₀,lt,_,pb,_⟩ := affine_params hm hk
  have pk := p₀.trans lt
  apply le_trans (b := (m:ℝ)^(p-1))
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_rpow pb,Real.log_rpow (zero_lt_one.trans p₀),
      Real.log_div (by positivity) (by positivity)]
    linarith [(div_le_iff₀ (Real.log_pos pk)).mp hp.1]
  apply Real.rpow_le_rpow_of_exponent_le p₀.le
  rw [le_div_iff₀ (by linarith : 0 < 1+u)]
  nlinarith [hp.2]

theorem profile (hm : 2 ≤ m) {g : ℕ → ℝ}
    (b : ∀ K, admissibleK m K → g K ∈ Icc (tilt m K) 1)
    (lim : Tendsto g (large m) (𝓝 t)) :
    Tendsto (fun K => F (lifts m K (g K))) (large m) (𝓝 ((m:ℝ)^(t-1))) := by
  obtain ⟨C,K₀,_,spec⟩ := Steer.uniform hm
  have e : ∀ᶠ K in large m, (m:ℝ)^(g K-1) ≤ F (lifts m K (g K)) ∧
      F (lifts m K (g K)) ≤ (m:ℝ)^(-(1-g K)/(1+Steer.overhead m K)) := by
    filter_upwards [large_ok,(eventually_ge_atTop K₀).filter_mono (show large m ≤ atTop from inf_le_left)]
      with K hk hK
    obtain ⟨l,_,s⟩ := spec K hK hk
    have hp : g K ∈ Icc (0:ℝ) 1 := ⟨(tilt_bounds hm hk).1.le.trans (b K hk).1,(b K hk).2⟩
    exact ⟨(le_max_right _ _).trans (lower hm hk hp),
      (upper_rate hm hk l s hp).trans (max_le (dominant hm hk (b K hk) l) le_rfl)⟩
  have pm : (m:ℝ) ≠ 0 := by positivity
  have l' : Tendsto (fun K => -(1-g K)/(1+Steer.overhead m K)) (large m) (𝓝 (t-1)) := by
    simpa only [add_zero,div_one,neg_sub] using! ((lim.const_sub 1).neg.div
      ((overhead_limit hm).const_add 1) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.rpow (lim.sub_const 1) (Or.inl pm))
    (tendsto_const_nhds.rpow l' (Or.inl pm))
    (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)


def segment (m K : ℕ) (s : ℝ) := (1-s)/2+s*tilt m K

theorem segment_mem (hm : 2 ≤ m) (hk : admissibleK m K) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    segment m K s ∈ Icc (tilt m K) 1 := by
  obtain ⟨_,b⟩ := tilt_bounds hm hk
  obtain ⟨l,u⟩ := hs
  unfold segment
  constructor <;> nlinarith

theorem segment_lim (hm : 2 ≤ m) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun K => F (lifts m K (segment m K s))) (large m) (𝓝 ((m:ℝ)^((1-s)/2-1))) := by
  apply profile hm (fun _ hk => segment_mem hm hk hs)
  simpa only [segment,mul_zero,add_zero] using! ((tilt_limit m).const_mul s).const_add ((1-s)/2)

end Lift

open Lift

theorem prove_affineLimits :
  ∀ m : ℕ, 2 ≤ m →
    alongK m (fun K => F (lifts m K (Real.log m / Real.log K))) (1 / m) ∧
    alongK m (fun K => F (lifts m K (1/2))) (1 / Real.sqrt m) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, alongK m
      (fun K => let A := lifts m K ((1-s)/2 + s*(Real.log m / Real.log K))
                Real.log (L A / F A)) ((1+s) / 2 * Real.log m) := by
  intro m hm
  let : NeZero m := ⟨by omega⟩
  have pm : 0 < (m:ℝ) := by positivity
  refine ⟨along.mpr ?_,along.mpr ?_,fun s hs => along.mpr ?_⟩
  · have h := profile hm (fun K hk => ⟨le_rfl,by linarith [(tilt_bounds hm hk).2]⟩) (tilt_limit m)
    simpa only [tilt,zero_sub,Real.rpow_neg_one,one_div] using h
  · have h := profile (g := fun _ => 1/2) hm (fun _ hk =>
      ⟨(tilt_bounds hm hk).2.le,by norm_num⟩) tendsto_const_nhds
    rw [show (1:ℝ)/2-1 = -(1/2) by ring,Real.rpow_neg pm.le,← Real.sqrt_eq_rpow] at h
    simpa only [one_div (Real.sqrt _)] using h
  have lim := segment_lim hm hs
  have inv := lim.inv₀ (Real.rpow_pos_of_pos pm _).ne'
  have b := inv.log (inv_ne_zero (Real.rpow_pos_of_pos pm _).ne')
  rw [Real.log_inv,Real.log_rpow pm,
    show -(((1-s)/2-1)*Real.log m) = (1+s)/2*Real.log m by ring] at b
  apply b.congr'
  filter_upwards [large_ok] with K hk
  have pp := segment_mem hm hk hs
  have hp : segment m K s ∈ Icc (0:ℝ) 1 :=
    ⟨(tilt_bounds hm hk).1.le.trans pp.1,pp.2⟩
  have e : L (lifts m K (segment m K s)) = 1 := common (crosses hm hk) hp
  change _ = Real.log (L (lifts m K (segment m K s)) / F (lifts m K (segment m K s)))
  rw [e,one_div]

end FeedbackProof
end
