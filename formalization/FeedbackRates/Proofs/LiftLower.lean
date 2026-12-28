module

public import FeedbackRates.Proofs.Lift

/-!
# Finite length covering on the projective line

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

open MeasureTheory

theorem covers_length (c : Word m → ℝ) (pr : 0 ≤ r)
    (cov : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ w : Word m, w.length = n ∧ |t-c w| ≤ r) :
    1 ≤ (m:ℝ)^n * r := by
  let S (w : Word m) := Icc (c w-r) (c w+r)
  have sub : Icc (-1 : ℝ) 1 ⊆ ⋃ w ∈ words m n, S w := by
    intro t ht
    obtain ⟨w,l,b⟩ := cov t ht
    rw [abs_le] at b
    exact mem_iUnion₂.mpr ⟨w,mem_words.mpr l,by constructor <;> linarith⟩
  have comp : IsCompact (⋃ w ∈ words m n, S w) :=
    (words m n).finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc
  have vol := (measureReal_mono (μ := volume) sub comp.measure_lt_top.ne).trans
    (measureReal_biUnion_finset_le _ _)
  have e (w) : volume.real (S w) = 2*r := by
    unfold S
    rw [Real.volume_real_Icc,max_eq_left (by linarith)]; ring
  simp only [e,Finset.sum_const,words_card,nsmul_eq_mul,Nat.cast_pow,Real.volume_real_Icc] at vol
  linarith [le_max_left ((1:ℝ)- -1) 0]

theorem image_bound (hm : 2 ≤ m) (hk : admissibleK m K) (p : ℝ)
    (w : Word m) (t : ℝ)
    (b : ‖(prod (lifts m K p) w).mulVec (point t)‖ ≤ z) :
    |multiplier K w|^(p-1) ≤ z ∧
    |multiplier K w|^p * |t - (-act K w 0/multiplier K w)| ≤ z := by
  have ne := mult_ne hm hk w
  have e : act K w t = multiplier K w * (t - (-act K w 0/multiplier K w)) := by
    rw [act_formula]
    field_simp
    ring
  rw [by_word] at b
  have l := (coord_pi _ 1).trans b
  have u := (coord_pi _ 0).trans b
  have ps := Real.rpow_pos_of_pos (abs_pos.mpr ne) (p-1)
  simp only [Pi.smul_apply,smul_eq_mul,point,Matrix.cons_val_zero,Matrix.cons_val_one,
    mul_one,abs_mul,abs_of_pos ps] at l u
  rw [e,abs_mul,← mul_assoc,plus _ ne] at u
  exact ⟨l,u⟩

theorem second_axis (hm : 2 ≤ m) (hk : admissibleK m K) (hp : p ∈ Icc (0:ℝ) 1) :
    (m:ℝ)^(p-1) ≤ F (lifts m K p) := by
  let : NeZero m := ⟨by omega⟩
  apply (F_limit _ pi_norm).2.2
  rintro _ ⟨n,hn,rfl⟩
  let z := ballRadius (lifts m K p) (fun x => ‖x‖) n
  have pz : 0 ≤ z := ball_nn _ pi_norm _
  apply (le_root pz (by positivity) hn).mpr
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]
  by_contra! lt
  have pm : 0 < (m:ℝ)^n := by positivity
  have cov : 1 ≤ (m:ℝ)^n * (z/((m:ℝ)^n)^p) := by
    apply covers_length (fun w => -act K w 0/multiplier K w) (by positivity)
    intro t ht
    obtain ⟨w,hw,bw⟩ := word_ball (lifts m K p) pi_norm n (point t) (point_norm (abs_le.mpr ht)).le
    obtain ⟨l,u⟩ := image_bound hm hk _ _ _ bw
    have big : (m:ℝ)^n ≤ |multiplier K w| := by
      by_contra! small
      exact lt.not_ge ((Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (mult_ne hm hk w)) small.le
        (sub_nonpos.mpr hp.2)).trans l)
    refine ⟨w,hw,?_⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow pm.le big hp.1) (abs_nonneg _)).trans u
  change z < _ at lt
  rw [Real.rpow_sub_one pm.ne',lt_div_iff₀ pm] at lt
  rw [← mul_div_assoc,one_le_div (by positivity)] at cov
  linarith

theorem lower (hm : 2 ≤ m) (hk : admissibleK m K) (hp : p ∈ Icc (0:ℝ) 1) :
    max (((m:ℝ)/K)^p) ((m:ℝ)^(p-1)) ≤ F (lifts m K p) := by
  let : NeZero m := ⟨by omega⟩
  exact max_le (first_axis (slope_ne hm hk) (Real.rpow_pos_of_pos (affine_params hm hk).2.2.2.1 _)
    (fun i => Real.rpow_le_rpow (by positivity) (Steer.slope_lower hm hk i) hp.1))
    (second_axis hm hk hp)

end Lift
end FeedbackProof
end
