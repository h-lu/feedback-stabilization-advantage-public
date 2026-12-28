module

public import FeedbackRates.Proofs.Determinant

/-!
# Planar products with constant determinant modulus

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {B : Family m 2}

theorem unimod_op (h : unimod B) (w : Word m) : 1 ≤ op eucl (prod B w) := by
  have e := unimod_prod h w
  rw [planar_det] at e
  have p := eucl_norm.op_nn (prod B w)
  have b := mul_le_mul_of_nonneg_left (second_le (prod B w)) p
  rw [e,← sq] at b
  exact (one_le_pow_iff_of_nonneg p (by decide : (2:ℕ) ≠ 0)).mp b

theorem unimod_L [NeZero m] (h : unimod B) : 1 ≤ L B := by
  apply (L_op_glb B eucl_norm).2
  rintro _ ⟨w,_,rfl⟩
  exact Real.one_le_rpow (unimod_op h w) (by positivity)

theorem unimod_strict [NeZero m] (h : unimod B) (s : F B < L B) : L B = 1 := by
  have p := zero_lt_one.trans_le (unimod_L h)
  choose w len e using (fun n => (minOp_least B eucl n).1)
  have t : Tendsto (fun j => (w j).length) atTop atTop := by
    simp only [len]; exact tendsto_id
  have lim : Tendsto (fun j => root (w j).length (op eucl (prod B (w j)))) atTop
      (𝓝 (L B)) := by simpa only [len, ← e] using L_limit B eucl_norm
  have aux := lim.mul (second_sequence p s w t lim)
  have t1 : Tendsto (fun j => root (w j).length (op eucl (prod B (w j))) *
      root (w j).length (second (prod B (w j)))) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with j
    rw [← root_mul (eucl_norm.op_nn _) (second_nn _), ← planar_det,unimod_prod h,root,
      Real.one_rpow]
  have eq := tendsto_nhds_unique aux t1
  nlinarith [unimod_L h]

theorem gap_regular [NeZero m] (s : F B < L B) : regular B := by
  have p := (F_nn B).trans_lt s
  obtain ⟨M,t,lm⟩ := maxOp_limit B
  obtain ⟨r,fr,rl⟩ := exists_between s
  obtain ⟨K,_,b⟩ := compression p t lm fr rl (lt_add_one _)
  intro i he
  have ub := b [i]
  have lb := L_pow B eucl_norm [i]
  simp only [List.length_singleton,pow_one,prod_cons,prod_nil,one_mul] at ub lb
  have eq := planar_det (B i)
  rw [he,abs_zero] at eq
  have e := (mul_eq_zero.mp eq.symm).resolve_left (p.trans_le lb).ne'
  rw [e,mul_zero] at ub
  exact p.not_ge ub

theorem unimod_F [NeZero m] (h : unimod B) : (Real.sqrt m)⁻¹ ≤ F B := by
  have b := det_lower (unimod_regular h)
  unfold unimod at h
  rw [neg_div,Real.rpow_neg (Finset.sum_nonneg (fun _ _ => by positivity))] at b
  simpa [h,Real.sqrt_eq_rpow] using b

theorem prove_planarUnit :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2,
    (unimod B → 1 ≤ L B ∧ (F B < L B ↔ F B < 1) ∧
      (F B < L B → L B = 1 ∧ (Real.sqrt m)⁻¹ ≤ F B)) ∧
    (¬ regular B → F B = L B) := by
  intro m hm B
  let : NeZero m := ⟨hm.ne'⟩
  constructor
  · intro h
    refine ⟨unimod_L h,⟨fun s => s.trans_eq (unimod_strict h s),
      fun f => f.trans_le (unimod_L h)⟩,fun s => ⟨unimod_strict h s,unimod_F h⟩⟩
  intro n
  exact (F_le_L B).eq_or_lt.resolve_right (fun s => n (gap_regular s))

end FeedbackProof
end
