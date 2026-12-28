module

public import FeedbackRates.Proofs.Words

/-!
# Balanced words and a factorial estimate for block sizes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Nat (factorial)

def counts (w : Word m) (i : Fin m) := w.count i

theorem counts_cons (i j : Fin m) (w : Word m) :
    counts (i::w) j = counts w j + if i = j then 1 else 0 := by
  simp [counts,List.count_cons]

theorem counts_sum (w : Word m) : ∑ i, counts w i = w.length := by
  induction w with
  | nil => simp [counts]
  | cons i w ih => simp [counts_cons,Finset.sum_add_distrib,ih]

def wordFiber (n : ℕ) (f : Fin m → ℕ) := (words m n).filter fun w => counts w = f

theorem words_card (m n : ℕ) : (words m n).card = m^n := by
  rw [words,Finset.card_image_of_injective _ List.ofFn_injective]
  simp

theorem fiber_succ (n : ℕ) (f : Fin m → ℕ) :
    (wordFiber (n+1) f).card =
    ∑ i, ((words m n).filter fun w => counts (i::w) = f).card := by
  let g : Fin m × Word m → Word m := fun p => p.1 :: p.2
  have e : words m (n+1) = (Finset.univ ×ˢ words m n).image g := by
    ext w
    cases w <;> simp [g]
  have inj : Function.Injective g := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h; simpa [g] using h
  unfold wordFiber
  rw [e,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_image inj.injOn,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem fiber_count (n : ℕ) (f : Fin m → ℕ) (s : ∑ i, f i = n) :
    (wordFiber n f).card * (∏ i, factorial (f i)) = factorial n := by
  induction n generalizing f with
  | zero =>
    have e : f = 0 := funext fun i => Nat.eq_zero_of_le_zero (s ▸
      Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have z : words m 0 = {[]} := by ext; simp
    have h : wordFiber 0 f = {[]} := by
      unfold wordFiber
      rw [z,Finset.filter_true_of_mem]
      intro w hw
      rw [Finset.mem_singleton.mp hw,e]
      ext; simp [counts]
    rw [h,e]
    simp
  | succ n ih =>
    rw [fiber_succ,Finset.sum_mul,Nat.factorial_succ,← s, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f i = 0
    · have e : ((words m n).filter fun w => counts (i::w) = f) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro w hw
        have g := congrFun (Finset.mem_filter.mp hw).2 i
        simp [counts_cons,hi] at g
      rw [e,Finset.card_empty,hi,zero_mul,zero_mul]
    let g (j) := f j - if i = j then 1 else 0
    have fg (j) : f j = g j + if i = j then 1 else 0 := by
      unfold g; by_cases e : i = j <;> simp [e]
      subst j
      omega
    have sg : ∑ j, g j = n := by
      simp_rw [fg] at s
      simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
        ite_true,Nat.add_right_cancel_iff] using s
    have fe : ((words m n).filter fun w => counts (i::w) = f) = wordFiber n g := by
      unfold wordFiber
      apply Finset.filter_congr
      intro w _
      simp only [funext_iff,counts_cons,fg,Nat.add_right_cancel_iff]
    have prodEq : ∏ j, factorial (f j) = f i * ∏ j, factorial (g j) := by
      have q (j) : factorial (f j) = (if i = j then f i else 1) * factorial (g j) := by
        by_cases e : i = j
        · subst j
          have a : f i = g i + 1 := by simpa using fg i
          rw [ite_eq_left rfl,a,Nat.factorial_succ]
        simp [g,e]
      simp_rw [q,Finset.prod_mul_distrib]
      simp
    rw [fe,prodEq,mul_left_comm,ih g sg]


theorem factorial_support (r k : ℕ) :
    factorial r * r^k ≤ factorial k * r^r := by
  rcases le_total r k with h|h
  · have e := Nat.factorial_mul_pow_sub_le_factorial h
    calc
      _ = factorial r * r^(k-r) * r^r := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel h]
      _ ≤ _ := Nat.mul_le_mul_right _ e
  have e : factorial r ≤ factorial k * r^(r-k) := by
    have z := Nat.factorial_mul_descFactorial (Nat.sub_le r k)
    rw [Nat.sub_sub_self h] at z
    exact z.symm.le.trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
  exact (Nat.mul_le_mul_right _ e).trans_eq (by rw [mul_assoc,← pow_add,Nat.sub_add_cancel h])

theorem factorial_min {r : ℕ} (p : 0 < r) (f : Fin m → ℕ) (s : ∑ i, f i = m*r) :
    factorial r ^ m ≤ ∏ i, factorial (f i) := by
  have b := Finset.prod_le_prod (s := Finset.univ) (fun i _ => factorial_support r (f i))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    s,Finset.prod_const,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,
    mul_comm r m] at b
  exact Nat.le_of_mul_le_mul_right b (by positivity)

theorem balanced_count {h r : ℕ} (pr : 0 < r) (mh : m*r = h) :
    m^h * factorial r^m ≤ (h+1)^m * factorial h := by
  let t := (words m h).image counts
  have card : t.card ≤ (h+1)^m := by
    let F (f : Fin m → ℕ) (i : Fin m) : Fin (h+1) := Fin.ofNat _ (f i)
    have eq (f) (hf : f ∈ t) (i) : (F f i).val = f i := by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hf
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (List.count_le_length.trans (mem_words.mp hw).le))
    rw [show (h+1)^m = (Finset.univ : Finset (Fin m → Fin (h+1))).card by simp]
    apply Finset.card_le_card_of_injOn F (fun _ _ => Finset.mem_univ _)
    intro f hf g hg e
    exact funext fun i => by rw [← eq f hf, ← eq g hg,e]
  have e : ∑ f ∈ t, (wordFiber h f).card = m^h := by
    unfold wordFiber
    rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_true_of_mem
      (fun _ h => Finset.mem_image_of_mem counts h),words_card]
  rw [← e,Finset.sum_mul]
  apply le_trans _ (Nat.mul_le_mul_right (factorial h) card)
  rw [← Nat.nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun f hf => ?_
  have s : ∑ i, f i = h := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hf
    exact (counts_sum w).trans (mem_words.mp hw)
  exact (Nat.mul_le_mul_left _ (factorial_min pr f (s.trans mh.symm))).trans_eq (fiber_count _ _ s)


theorem polynomial_small {b : ℝ} (p : 1 < b) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^m ≤ b^n := by
  have pb := zero_lt_one.trans p
  have t := ((tendsto_pow_const_div_const_pow_of_one_lt m p).comp
    (tendsto_add_atTop_nat 1)).mul_const b
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt_const zero_lt_one] with n hn
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ,
    div_mul_eq_div_div, div_mul_cancel₀ _ pb.ne'] at hn
  exact ((div_lt_one (pow_pos pb n)).mp hn).le

variable {K h n : ℕ}

theorem affine_params (hm : 2 ≤ m) (hk : admissibleK m K) :
    1 < (m:ℝ) ∧ (m:ℝ) < K ∧ 1 < (m:ℝ)*K ∧ 0 < (m:ℝ)/K ∧ (m:ℝ)/K < 1 := by
  have p : 1 < (m:ℝ) := by exact_mod_cast hm
  have b : (m:ℝ) < K := by exact_mod_cast (show m < K from (Nat.le_self_pow
    (by decide : (2:ℕ) ≠ 0) m).trans_lt hk.1)
  have u := p.trans b
  exact ⟨p,b,one_lt_mul_of_lt_of_le p u.le,by positivity,(div_lt_one (by positivity)).mpr b⟩

theorem contraction_pos (hm : 2 ≤ m) (hk : admissibleK m K) : 0 < contraction m K := by
  obtain ⟨_,_,a,b,-⟩ := affine_params hm hk
  exact mul_pos (zero_lt_one.trans a) (pow_pos b _)

theorem exponent_pos (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4) :
    0 < exponent m K := by
  exact div_pos (Real.log_pos (by norm_num)) <| Real.log_pos
    ((one_lt_div (contraction_pos hm hk)).mpr (by linarith))

theorem block_exists (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4) :
    ∃ h, blockSize m K h := by
  have p := (affine_params hm hk).1
  have pm := zero_lt_one.trans p
  have dp : 0 < delta (exponent m K) := by have := exponent_pos hm hk q; unfold delta; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (polynomial_small (Real.one_lt_rpow p dp) m)
  let h := 2*m*(N+1)
  have hp : 0 < h := by unfold h; positivity
  have e : m * (2*(N+1)) = h := by unfold h; ring
  have b := hN h (by nlinarith)
  have cnt : (m:ℝ)^h * (factorial (2*(N+1)) : ℝ)^m ≤
      ((h:ℝ)+1)^m * (factorial h : ℝ) := by
    exact_mod_cast balanced_count (by positivity) e
  refine ⟨h,hp,dvd_mul_right _ _,?_⟩
  have div : h/m = 2*(N+1) := by rw [← e,Nat.mul_div_cancel_left _ (by omega)]
  rw [div]
  apply le_of_mul_le_mul_left _ (pow_pos (Real.rpow_pos_of_pos pm (delta (exponent m K))) h)
  apply le_trans _ (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _))
  rw [← mul_assoc,← Real.rpow_mul_natCast pm.le,← Real.rpow_add pm,show
    delta (exponent m K) * (h:ℝ) + (1 - delta (exponent m K)) * h = h by ring,
    Real.rpow_natCast]
  exact cnt

end FeedbackProof
end
