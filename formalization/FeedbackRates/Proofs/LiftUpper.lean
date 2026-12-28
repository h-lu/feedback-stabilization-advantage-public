module

public import FeedbackRates.Proofs.LiftLower

/-!
# Feedback rates from uniform projective steering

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

theorem select_length {c C : ℝ} (pm : 1 < (m:ℝ)) (hu : 0 ≤ u) (pn : 0 < n)
    (pc : 0 < c) (hr : (m:ℝ)^(-(1-p)/(1+u)) < r) :
    ∃ N ≥ 1, (c * (m:ℝ)^(n*N))^(p-1) ≤ (1/2)*r^((1+u)*n*N+C) := by
  have pu : 0 < 1+u := by linarith
  have pr := (Real.rpow_pos_of_pos (zero_lt_one.trans pm) _).trans hr
  have le : (m:ℝ)^(p-1) < r^(1+u) := by
    have b := Real.rpow_lt_rpow (by positivity) hr pu
    rwa [← Real.rpow_mul (by positivity),div_mul_cancel₀ _ pu.ne',neg_sub] at b
  have e := geometric_lt (by positivity)
    (pow_lt_pow_left₀ le (by positivity) pn.ne') (c^(p-1)/((1/2)*r^C))
  obtain ⟨N,l,b⟩ := (e.and (eventually_ge_atTop 1)).exists
  refine ⟨N,b,?_⟩
  rw [Real.mul_rpow pc.le (by positivity),← Real.rpow_natCast_mul (by positivity),mul_comm _ (p-1),
    Real.rpow_mul_natCast (by positivity),pow_mul,Real.rpow_add pr,
    Real.rpow_mul_natCast pr.le,Real.rpow_mul_natCast pr.le]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at l
  linarith

theorem upper_rate (hm : 2 ≤ m) (hk : admissibleK m K) (hu : 0 ≤ u) (st : steering m K u)
    (hp : p ∈ Icc (0:ℝ) 1) :
    F (lifts m K p) ≤ max (((m:ℝ)/K)^p) ((m:ℝ)^(-(1-p)/(1+u))) := by
  let : NeZero m := ⟨by omega⟩
  by_contra! lt
  let r := F (lifts m K p)
  obtain ⟨ht,hr⟩ := max_lt_iff.mp lt
  obtain ⟨pm,_,_,pb,b⟩ := affine_params hm hk
  have pr : 0 < r := (Real.rpow_pos_of_pos pb _).trans ht
  have r1 : r ≤ 1 := (F_le_L _).trans_eq (common (crosses hm hk) hp)
  obtain ⟨n,c,C,pn,pc,_,ret⟩ := st
  obtain ⟨N,pN,le⟩ := select_length (C := C) pm hu pn pc hr
  have sl : slope m K (lo hm) = -((m:ℝ)/K) := by simp [slope,lo,neg_div]
  have ab : |slope m K (lo hm)| = (m:ℝ)/K := by rw [sl,abs_neg,abs_of_pos pb]
  have on : ∀ x, shrinks (lifts m K p) r x := by
    refine plane_cases (P := shrinks (lifts m K p) r) (fun _ h => shrinks_smul h) ?_ ?_
    · apply shrinks_eigen (lo hm) (axis_step (slope m K) p _)
      rwa [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (slope_ne hm hk _)) _),
        plus _ (slope_ne hm hk _),ab]
    refine shrinks_entry (S := Icc (-1:ℝ) 1) pr (lo hm) (ab.trans_lt b) ?step
      (Icc_mem_nhds (by norm_num) zero_lt_one) ?good
    case good =>
      intro t h
      apply shrinks_return (S := Icc (-1:ℝ) 1) pr (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        (fun _ h => abs_le.mpr h) h
      intro y hy
      obtain ⟨w,hw,mw,_,lw⟩ := ret N pN y hy
      refine ⟨w,_,_,hw,by_word K p w y,?_⟩
      rw [abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (mult_ne hm hk w)) _)]
      apply (Real.rpow_le_rpow_of_nonpos (by positivity) mw (sub_nonpos.mpr hp.2)).trans
      apply le.trans
      rw [← Real.rpow_natCast r w.length]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge pr r1 lw) (by norm_num)
    intro y
    refine ⟨|slope m K (lo hm)|^(p-1),?_⟩
    simpa only [lift,lifts,lo,Nat.cast_zero,add_zero] using point_step (slope m K) p (lo hm) y
  exact (lt_irrefl r) (shrinks_F pr.le on)

end Lift

theorem prove_affineReturns :
  ∀ m : ℕ, 2 ≤ m → ∃ (C : ℝ) (K₀ : ℕ), 0 < C ∧ ∀ K ≥ K₀, admissibleK m K →
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ C * Real.log (Real.log K) / Real.log K ∧ steering m K u ∧
      ∀ p ∈ Icc (0 : ℝ) 1,
        let b := (m : ℝ) / K
        let A := lifts m K p
        L A = 1 ∧ max (b ^ p) ((m : ℝ) ^ (p-1)) ≤ F A ∧
          F A ≤ max (b ^ p) ((m : ℝ) ^ (-(1-p)/(1+u))) := by
  intro m hm
  let : NeZero m := ⟨by omega⟩
  obtain ⟨C,K₀,pc,all⟩ := Steer.uniform hm
  refine ⟨C,K₀,pc,fun K hK hk => ?_⟩
  obtain ⟨l,h,s⟩ := all K hK hk
  exact ⟨_,l,h,s,fun p hp => ⟨Lift.common (Lift.crosses hm hk) hp,Lift.lower hm hk hp,
    Lift.upper_rate hm hk l s hp⟩⟩

end FeedbackProof
end
