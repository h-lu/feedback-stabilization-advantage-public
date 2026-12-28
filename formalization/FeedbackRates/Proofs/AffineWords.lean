module

public import FeedbackRates.Proofs.Balanced

/-!
# Affine words in chronological order and recovery of their final letter

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {K h n : ℕ}

@[simp] theorem act_nil (K : ℕ) (t : ℝ) : act (m := m) K [] t = t := rfl

@[simp] theorem act_cons (K : ℕ) (i : Fin m) (w : Word m) (t : ℝ) :
    act K (i::w) t = act K w (slope m K i * t + i.val) := rfl

theorem act_append (K : ℕ) (u v : Word m) (t : ℝ) :
    act K (u ++ v) t = act K v (act K u t) := List.foldl_append

@[simp] theorem mult_nil (K : ℕ) : multiplier (m := m) K [] = 1 := rfl

@[simp] theorem mult_cons (K : ℕ) (i : Fin m) (w : Word m) :
    multiplier K (i::w) = slope m K i * multiplier K w := by simp [multiplier]

theorem mult_append (K : ℕ) (u v : Word m) :
    multiplier K (u ++ v) = multiplier K u * multiplier K v := by simp [multiplier]

theorem act_formula (K : ℕ) (w : Word m) (t : ℝ) :
    act K w t = multiplier K w * t + act K w 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    rw [act_append,act_append,mult_append,ih]
    simp only [act_cons,act_nil,mult_cons,mult_nil]
    ring

theorem act_linear (K : ℕ) (w : Word m) (s t : ℝ) :
    act K w s - act K w t = multiplier K w * (s-t) := by
  rw [act_formula K w s,act_formula K w t]; ring

theorem slope_ne (hm : 2 ≤ m) (hk : admissibleK m K) (i : Fin m) : slope m K i ≠ 0 := by
  obtain ⟨p,k,_,_,_⟩ := affine_params hm hk
  have mp := zero_lt_one.trans p
  have kp := mp.trans k
  unfold slope
  split_ifs
  · exact div_ne_zero (neg_ne_zero.mpr mp.ne') kp.ne'
  · exact mul_ne_zero mp.ne' kp.ne'
  exact mp.ne'

theorem mult_ne (hm : 2 ≤ m) (hk : admissibleK m K) (w : Word m) : multiplier K w ≠ 0 := by
  induction w with
  | nil => simp
  | cons i w ih => rw [mult_cons]; exact mul_ne_zero (slope_ne hm hk i) ih

theorem slope_bound (hm : 2 ≤ m) (hk : admissibleK m K) (i : Fin m) :
    |slope m K i| ≤ (m:ℝ)*K := by
  obtain ⟨p,k,a,b,c⟩ := affine_params hm hk
  unfold slope
  split_ifs
  · rw [neg_div,abs_neg,abs_of_pos b]
    exact (c.trans a).le
  · exact (abs_of_pos (zero_lt_one.trans a)).le
  rw [abs_of_pos (zero_lt_one.trans p)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (p.trans k).le

theorem translation_bound (hm : 2 ≤ m) (hk : admissibleK m K) (w : Word m) :
    |act K w 0| ≤ (K:ℝ)^w.length * ((m:ℝ)^w.length - 1) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    obtain ⟨p,k,a,_,_⟩ := affine_params hm hk
    rw [act_append,act_cons,act_nil,List.length_append,List.length_singleton,pow_succ,pow_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (i.val:ℝ) by positivity)]
    apply (add_le_add (mul_le_mul (slope_bound hm hk i) ih (abs_nonneg _)
      (zero_lt_one.trans a).le) le_rfl).trans
    have ci : (i.val:ℝ) ≤ m - 1 := by
      rw [le_sub_iff_add_le]; exact_mod_cast i.isLt
    have u := ci.trans (le_mul_of_one_le_left (sub_nonneg.mpr p.le)
      (one_le_pow₀ (p.trans k).le : 1 ≤ (K:ℝ)^(w.length+1)))
    rw [pow_succ] at u
    linarith

theorem slope_int (hm : 2 ≤ m) (hk : admissibleK m K) (i : Fin m) :
    ∃ z : ℤ, (K:ℝ) * slope m K i = (m:ℝ) * z := by
  have p := (affine_params hm hk).2.1
  have pk := (Nat.cast_nonneg _).trans_lt p
  unfold slope
  split_ifs
  · exact ⟨-1,by push_cast; field_simp⟩
  · exact ⟨(K:ℤ)^2,by push_cast; ring⟩
  exact ⟨K,by push_cast; ring⟩

theorem translation_last (hm : 2 ≤ m) (hk : admissibleK m K) (i : Fin m) {w : Word m}
    (h : ∃ z : ℤ, (K:ℝ)^w.length * act K w 0 = z) :
    ∃ z : ℤ, (K:ℝ)^(w.length+1) * act K (w ++ [i]) 0 =
      (m:ℝ) * z + (K:ℝ)^(w.length+1) * i.val := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := slope_int hm hk i
  refine ⟨y*x,?_⟩
  rw [act_append,act_cons,act_nil,Int.cast_mul,mul_add,← mul_assoc (m:ℝ),← hy,← hx,pow_succ]
  ring

theorem translation_int (hm : 2 ≤ m) (hk : admissibleK m K) (w : Word m) :
    ∃ z : ℤ, (K:ℝ)^w.length * act K w 0 = z := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0,by simp⟩
  | append_singleton w i ih =>
    obtain ⟨z,hz⟩ := translation_last hm hk i ih
    exact ⟨m*z+(K:ℤ)^(w.length+1)*i.val,by
      rw [List.length_append,List.length_singleton,hz]; push_cast; rfl⟩


theorem last_recover (hm : 2 ≤ m) (hk : admissibleK m K) {u v : Word m} {i j : Fin m}
    (l : u.length = v.length) (e : act K (u ++ [i]) 0 = act K (v ++ [j]) 0) : i = j := by
  obtain ⟨a,ha⟩ := translation_last hm hk i (translation_int hm hk u)
  obtain ⟨b,hb⟩ := translation_last hm hk j (translation_int hm hk v)
  rw [l,e,hb] at ha
  have d : (m:ℤ) ∣ (K:ℤ)^(v.length+1)*((i.val:ℤ)-j.val) := by
    refine ⟨b-a,?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  have cp : IsCoprime (m:ℤ) ((K:ℤ)^(v.length+1)) := hk.2.symm.isCoprime.pow_right
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (cp.dvd_of_dvd_mul_left d) (by omega)
  exact Fin.ext (by omega)

theorem translation_inj (hm : 2 ≤ m) (hk : admissibleK m K) {u v : Word m}
    (l : u.length = v.length) (e : act K u 0 = act K v 0) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp l.symm).symm
  | append_singleton u i ih =>
    cases v using List.reverseRecOn with
    | nil => simp at l
    | append_singleton v j =>
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at l
      have eq := last_recover hm hk l e
      subst j
      rw [act_append,act_append,act_cons,act_cons,act_nil,act_nil,add_left_inj] at e
      rw [ih l (mul_left_cancel₀ (slope_ne hm hk i) e)]

theorem slope_prod (hm : 2 ≤ m) (hk : admissibleK m K) :
    ∏ i, slope m K i = -(m:ℝ)^m := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have e (l : Fin m) : slope m K l =
      (m:ℝ) * (if l = i then -(K:ℝ)⁻¹ else 1) * (if l = j then (K:ℝ) else 1) := by
    have h : l.val = 0 ↔ l = i := by rw [Fin.ext_iff]
    have g : l.val = 1 ↔ l = j := by rw [Fin.ext_iff]
    simp only [slope,h,g]
    by_cases z : l = i
    · simp [z,ne,div_eq_mul_inv]
    simp [z]
  have pk := ((Nat.cast_nonneg _).trans_lt (affine_params hm hk).2.1).ne'
  simp_rw [e,Finset.prod_mul_distrib]
  simp [pk]

theorem block_div (bh : blockSize m K h) : m ∣ h :=
  dvd_trans (dvd_mul_left _ _) bh.2.1

theorem balanced_mult (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h)
    {w : Word m} (cw : ∀ i, w.count i = h/m) : multiplier K w = (m:ℝ)^h := by
  have ev : Even (h/m) := by
    rw [even_iff_two_dvd,Nat.dvd_div_iff_mul_dvd (block_div bh),mul_comm]
    exact bh.2.1
  rw [multiplier,Finset.prod_list_map_count,Finset.prod_subset (Finset.subset_univ _)
    (by intro i _ hi; rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi),pow_zero])]
  simp_rw [cw]
  rw [Finset.prod_pow,slope_prod hm hk,ev.neg_pow,← pow_mul,Nat.mul_div_cancel' (block_div bh)]

end FeedbackProof
end
