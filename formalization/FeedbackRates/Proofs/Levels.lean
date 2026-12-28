module

public import FeedbackRates.Proofs.Digits
public import FeedbackRates.Proofs.Adjustment

/-!
# A common mass bound, independent digits and exact cost of the contractions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {q R : ℝ} {K j N : ℕ}

def levelScale (q R : ℝ) (j : ℕ) := R^j * q^(depth q R j)

theorem depth_zero (q R : ℝ) : depth q R 0 = 0 := by simp [depth]

theorem depth_le (pq : 0 < q) (hq : q < 1) (hR : 1 ≤ R) (j : ℕ) :
    (depth q R j : ℝ) ≤ j * Real.log R / Real.log (1/q) := by
  have p := Real.log_pos ((one_lt_div pq).mpr hq)
  have := Real.log_nonneg hR
  exact Nat.floor_le (by positivity)

theorem level_bound (pq : 0 < q) (hq : q < 1) (hR : 1 ≤ R) (j : ℕ) :
    1 ≤ levelScale q R j ∧ levelScale q R j < q⁻¹ := by
  have p := Real.log_pos ((one_lt_div pq).mpr hq)
  have pr := zero_lt_one.trans_le hR
  have lo := (le_div_iff₀ p).mp (depth_le pq hq hR j)
  have hi := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (j * Real.log R / Real.log (1/q)))
  rw [one_div,Real.log_inv] at lo
  change (j:ℝ)*Real.log R < ((depth q R j:ℝ)+1)*Real.log (1/q) at hi
  rw [one_div,Real.log_inv] at hi
  unfold levelScale
  rw [← Real.log_le_log_iff zero_lt_one (by positivity),← Real.log_lt_log_iff (by positivity)
    (by positivity),Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_inv]
  constructor <;> linarith

theorem depth_mono (pq : 0 < q) (hq : q < 1) (hR : 1 ≤ R) (j : ℕ) :
    depth q R j ≤ depth q R (j+1) := by
  have := Real.log_pos ((one_lt_div pq).mpr hq)
  have := Real.log_nonneg hR
  apply Nat.floor_mono
  gcongr
  exact Nat.le_succ _

theorem level_tail (pq : 0 < q) (hq : q < 1) (hR : q⁻¹ < R) (j : ℕ) :
    let l := depth q R (j+1) - depth q R j
    0 < l ∧ q^l ≤ q⁻¹*R⁻¹ := by
  have h := ((one_lt_inv₀ pq).mpr hq).trans hR
  have pr := zero_lt_one.trans h
  let l := depth q R (j+1) - depth q R j
  have e : levelScale q R (j+1) = levelScale q R j * (q^l*R) := by
    unfold levelScale
    have f : depth q R (j+1) = depth q R j + l := (Nat.add_sub_of_le (depth_mono pq hq h.le _)).symm
    rw [f,pow_add,pow_succ]; ring
  have b := (level_bound pq hq h.le (j+1)).2
  rw [e] at b
  have up := (le_mul_of_one_le_left (by positivity : 0 ≤ q^l*R)
    (level_bound pq hq h.le j).1).trans_lt b
  refine ⟨?_,by rw [← div_eq_mul_inv,le_div_iff₀ pr]; exact up.le⟩
  change 0 < l
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,pow_zero,one_mul] at up
  exact hR.not_ge up.le

theorem exponent_identity (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4) :
    contraction m K ^ exponent m K = 1/2 ∧ exponent m K ≤ 1/2 := by
  have p := contraction_pos hm hk
  have ll := Real.log_pos ((one_lt_div p).mpr (show contraction m K < 1 by linarith))
  constructor
  · apply Real.log_injOn_pos (Real.rpow_pos_of_pos p _) (by norm_num)
    rw [Real.log_rpow p,exponent,one_div,Real.log_inv,one_div,Real.log_inv]
    rw [one_div,Real.log_inv] at ll
    have lq : Real.log (contraction m K) ≠ 0 := by linarith
    field_simp
  rw [exponent,div_le_iff₀ ll]
  have b : (2:ℝ)^2 ≤ 1/contraction m K := by rw [le_div_iff₀ p]; linarith
  have e := Real.log_le_log (by norm_num) b
  rw [Real.log_pow] at e
  push_cast at e
  linarith

theorem digit_params (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4) :
    DigitParams (contraction m K) (((m:ℝ)/K)^4) := by
  obtain ⟨_,_,a,p,_⟩ := affine_params hm hk
  exact ⟨contraction_pos hm hk,q,by positivity,
    (le_mul_of_one_le_left (pow_nonneg p.le 4) a.le).trans q.le⟩

theorem mass_digits (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4)
    (hR : (contraction m K)⁻¹ < R) {M : ℝ} (m2 : 2 ≤ M) (mb : 2*(contraction m K)⁻¹ ≤ M)
    (j : ℕ) : massY (digitsAt m K R j) M (exponent m K) R := by
  let t := contraction m K
  let d := ((m:ℝ)/K)^4
  let l := depth t R (j+1) - depth t R j
  let c := levelScale t R j
  have pq : 0 < t := contraction_pos hm hk
  have hq : t < 1 := q.trans (by norm_num)
  have h := ((one_lt_inv₀ pq).mpr hq).trans hR
  obtain ⟨i,jb⟩ := level_bound pq hq h.le j
  obtain ⟨lp,lt⟩ := level_tail pq hq hR j
  have e : digitsAt m K R j = (fun x => c*x) '' binarySums t d l := by
    ext v
    constructor
    · rintro ⟨x,hx,eq⟩
      exact ⟨_,⟨x,hx,rfl⟩,eq.symm⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  rw [e]
  exact binary_mass (digit_params hm hk q) (exponent_pos hm hk q) (exponent_identity hm hk q).1
    lp (zero_lt_one.trans h) i jb.le lt m2 mb


theorem five_letters (hm : 2 ≤ m) (K : ℕ) {d : ℝ} (e : d = ((m:ℝ)/K)^4 ∨ d = 1) :
    ∃ w : Word m, w.length = 5 ∧ ∀ t, act K w t = contraction m K * t + d := by
  rcases e with rfl|rfl
  · refine ⟨[hi hm,lo hm,lo hm,lo hm,lo hm],rfl,fun t => ?_⟩
    simp only [act_low,act_high,act_nil,contraction]
    ring
  refine ⟨[lo hm,lo hm,lo hm,lo hm,hi hm],rfl,fun t => ?_⟩
  simp only [act_low,act_high,act_nil,contraction]
  ring

theorem digit_word (hm : 2 ≤ m) (K l : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, x i = ((m:ℝ)/K)^4 ∨ x i = 1) :
    ∃ w : Word m, w.length = 5*l ∧ ∀ t, act K w t =
      contraction m K ^ l * t + ∑ i ∈ Finset.range l, contraction m K ^ i * x i := by
  induction l generalizing x with
  | zero => exact ⟨[],by simp⟩
  | succ l ih =>
    obtain ⟨w,lw,bw⟩ := ih (fun i => x (i+1)) (fun i => hx _)
    obtain ⟨v,lv,bv⟩ := five_letters hm K (hx 0)
    refine ⟨w ++ v,by rw [List.length_append,lw,lv]; omega,fun t => ?_⟩
    rw [act_append,bv,bw,Finset.sum_range_succ',mul_add]
    simp only [Finset.mul_sum,pow_succ',mul_assoc,pow_zero,one_mul]
    ring

theorem levels_word (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4)
    (hR : 1 ≤ R) (N : ℕ) (y : Fin N → ℝ) (hy : ∀ j, y j ∈ digitsAt m K R j.val) :
    ∃ w : Word m, w.length = 5 * depth (contraction m K) R N ∧
      ∀ t, act K w t = contraction m K^(depth (contraction m K) R N)*t +
        ∑ j, (R^j.val)⁻¹ * y j := by
  have pq := contraction_pos hm hk
  have pq1 : contraction m K < 1 := by linarith
  have pr := zero_lt_one.trans_le hR
  induction N with
  | zero => exact ⟨[],by simp [depth_zero]⟩
  | succ N ih =>
    obtain ⟨w,lw,bw⟩ := ih (fun j => y j.castSucc) (fun j => hy _)
    let D := depth (contraction m K) R
    let l := D (N+1) - D N
    have e : D (N+1) = D N + l := (Nat.add_sub_of_le (depth_mono pq pq1 hR _)).symm
    obtain ⟨x,hx,ex⟩ := hy (Fin.last N)
    obtain ⟨v,lv,bv⟩ := digit_word hm K l x hx
    refine ⟨v ++ w,?_,fun t => ?_⟩
    · rw [List.length_append,lv,lw]
      change 5*l + 5*D N = 5*D (N+1)
      omega
    rw [act_append,bw,bv,Fin.sum_univ_castSucc,ex]
    simp only [Fin.val_castSucc,Fin.val_last]
    change contraction m K ^ (N |> D) * (contraction m K^l*t + _) + _ =
      contraction m K ^ (D (N+1))*t + (_ + _)
    rw [e,pow_add,← mul_assoc (R^N)⁻¹,← mul_assoc (R^N)⁻¹,inv_mul_cancel₀ (by positivity)]
    unfold D l
    ring

theorem separated_increase {X : Set ℝ} {M M' γ : ℝ} (b : separatedX X M γ R)
    (p : 0 < M) (pr : 0 < R) (le : M ≤ M') : separatedX X M' γ R := by
  obtain ⟨fin,bd,c,s⟩ := b
  exact ⟨fin,bd.trans (Icc_subset_Icc (neg_le_neg le) le),c,
    fun _ hx _ hy ne => le_trans (by gcongr) (s _ hx _ hy ne)⟩

theorem prove_levelSets :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    ∀ h, blockSize m K h → ∃ (M : ℝ) (n₀ : ℕ), 2 ≤ M ∧
    ∀ n ≥ n₀, h ∣ n →
      let R := (m : ℝ)^n
      let q := contraction m K
      separatedX (preimages m K h n) M (exponent m K) R ∧
      (∀ j, massY (digitsAt m K R j) M (exponent m K) R) ∧
      ∀ (N : ℕ) (y : Fin N → ℝ), (∀ j, y j ∈ digitsAt m K R j.val) →
        ∃ w : Word m, w.length = 5 * depth q R N ∧
          ∀ t, act K w t = q^(depth q R N) * t + ∑ j, (R^j.val)⁻¹ * y j := by
  intro m K hm hk q h bh
  have p := (affine_params hm hk).1
  have k := p.trans (affine_params hm hk).2.1
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt p).eventually
    (eventually_gt_atTop (contraction m K)⁻¹))
  let M := max 2 (max ((K:ℝ)^h) (2*(contraction m K)⁻¹))
  have pm : 2 ≤ M := le_max_left _ _
  refine ⟨M,n₀,pm,fun n hn dvd => ?_⟩
  have l := one_le_pow₀ p.le (n := n)
  exact ⟨separated_increase (separated_pre hm hk bh dvd) (by positivity)
      (zero_lt_one.trans_le l) (le_max_of_le_right (le_max_left _ _)),
    mass_digits hm hk q (hn₀ n hn) pm (le_max_of_le_right (le_max_right _ _)),
    levels_word hm hk q l⟩

end FeedbackProof
end
