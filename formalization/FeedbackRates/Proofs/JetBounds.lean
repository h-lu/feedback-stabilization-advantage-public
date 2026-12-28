module

public import FeedbackRates.Proofs.MomentBox

/-!
# A quantitative obstruction to bounded-height interpolation of exponential values

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable [Fintype ι] {c t : ι → ℝ} {l : ℕ}

theorem exponential (y : ℝ) : HasSum (fun n : ℕ => y ^ n / n.factorial) (exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

theorem expand (t c : ι → ℝ) (l : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ => moment t c (l+n) * (x^n / n.factorial)) (jet Finset.univ t c l x) := by
  have e := hasSum_sum (s := Finset.univ) (fun i _ =>
    (exponential (t i*x)).mul_left (c i * t i ^ l))
  refine e.congr_fun fun n => ?_
  rw [moment,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow,pow_add]; ring

theorem global (num : (Fintype.card ι : ℝ) ≤ exp H) (b : 0 < B)
    (ht : ∀ i, |t i| ≤ B) (sc : ∀ i, |c i| ≤ exp H) (k : ℕ) :
    |moment t c k| ≤ exp (2*H) * B^k := by
  apply sum_bound num (by positivity)
  intro i
  rw [abs_mul,abs_pow]
  exact mul_le_mul (sc i) (pow_le_pow_left₀ (abs_nonneg _) (ht i) k)
    (by positivity) (Real.exp_pos _).le

theorem vanish_bound (num : (Fintype.card ι : ℝ) ≤ exp H) (b : 0 < B)
    (ht : ∀ i, |t i| ≤ B) (sc : ∀ i, |c i| ≤ exp H)
    (sm : ∀ k < m, |moment t c k| ≤ exp (-(17*H)) * B^k)
    (mx : exp 1 * B * |x| ≤ H) (k : 19*H + l ≤ m) :
    |jet Finset.univ t c l x| ≤ exp (-(16*H)) * B^l := by
  have bound (n) :
      |moment t c (l+n)| ≤ exp (n - 17*H) * B^(l+n) := by
    rcases lt_or_ge (l+n) m with f|f
    · refine (sm _ f).trans ?_
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
    refine (global num b ht sc _).trans ?_
    have e : (m:ℝ) ≤ l + (n:ℝ) := by exact_mod_cast f
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have p (n : ℕ) : |moment t c (l+n) * (x^n / n.factorial)| ≤
      exp (-(17*H))*B^l * ((exp 1 * B * |x|)^n/n.factorial) := by
    rw [abs_mul,abs_div,abs_pow,Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_right (bound n) (by positivity : 0 ≤ |x|^n / n.factorial)).trans ?_
    rw [pow_add,mul_pow,mul_pow,← Real.exp_nat_mul,mul_one,Real.exp_sub,Real.exp_neg]
    exact le_of_eq (by ring)
  have g := (exponential (exp 1 * B * |x|)).mul_left (exp (-(17*H))*B^l)
  have w : exp (-(17*H))*B^l * exp (exp 1 * B * |x|) ≤ exp (-(16*H)) * B^l := by
    rw [mul_right_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have v := expand t c l x
  rw [abs_le]
  exact ⟨neg_le.mp ((hasSum_le (fun n => neg_le_abs _ |>.trans (p n)) v.neg g).trans w),
    (hasSum_le (fun n => le_trans (le_abs_self _) (p n)) v g).trans w⟩


theorem short_jet [Fintype κ] {K : ℕ} {u : κ → ℝ}
    (ht : Function.Injective t) (hu : Function.Injective u)
    (dims : Fintype.card ι ≤ (n+1)*Fintype.card κ)
    (num : (Fintype.card ι : ℝ) ≤ exp H) (h : 1 ≤ H) (b : 0 < B)
    (size : ∀ i, |t i| ≤ B) (len : ∀ j, exp 1 * B * |u j| ≤ H)
    (k1 : 1 ≤ (K:ℝ))
    (gap : 24*(19*(K*H) + n + 1)*K < (Fintype.card ι:ℝ)) :
    ∃ c : ι → ℝ, (∀ i, Zval (c i)) ∧ (∀ i, |c i| ≤ exp H) ∧
      ∃ j, ∃ l ≤ n, jet Finset.univ t c l (u j) ≠ 0 ∧
        |jet Finset.univ t c l (u j)| ≤ exp (-(16*(K*H))) * B^l := by
  have hK : H ≤ K*H := le_mul_of_one_le_left (by linarith) k1
  have gK : exp H ≤ exp (K*H) := Real.exp_le_exp.mpr hK
  let m := ⌈19*(K*H) + n⌉₊
  have cards : 24*m*K < Fintype.card ι := by
    have e : (m:ℝ) < 19*(K*H) + n + 1 := Nat.ceil_lt_add_one (by positivity)
    exact_mod_cast (show 24*(m:ℝ)*K < Fintype.card ι by nlinarith)
  obtain ⟨c,hc,z,s,w⟩ := small h num k1 cards t b size
  have non : ¬ ∀ j, ∀ l ≤ n, jet Finset.univ t c l (u j) = 0 :=
    fun e => hc (jets_independent ht hu dims e)
  push Not at non
  obtain ⟨j,l,k,e⟩ := non
  have k' : (l:ℝ) ≤ n := by exact_mod_cast k
  exact ⟨c,z,s,j,l,k,e,vanish_bound (num.trans gK) b size
    (fun i => (s i).trans gK) w ((len j).trans hK)
    ((add_le_add le_rfl k').trans (Nat.le_ceil _))⟩

theorem integral_lower {v : ℝ} (hx : x ≠ 0) (d : 0 < v) (z : Zval (v*x)) :
    1 ≤ v*|x| := by
  obtain ⟨k,e⟩ := z
  rw [← abs_of_pos d,← abs_mul,e,← Int.cast_abs]
  have kn : k ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at e
    exact mul_ne_zero d.ne' hx e
  exact_mod_cast Int.one_le_abs kn

theorem entropy [Fintype κ] {u : κ → ℝ}
    (ht : Function.Injective t) (hu : Function.Injective u)
    (dims : Fintype.card ι ≤ Fintype.card κ)
    (num : (Fintype.card ι : ℝ) ≤ exp H) (h : 1 ≤ H) (b : 0 < B)
    (size : ∀ i, |t i| ≤ B) (len : ∀ j, exp 1 * B * |u j| ≤ H)
    (den : ∀ j, ∃ d : ℝ, 0 < d ∧ d ≤ exp H ∧ ∀ i, Zval (d*exp (t i*u j))) :
    (Fintype.card ι:ℝ) ≤ 24*(19*H+1) := by
  by_contra! e
  obtain ⟨c,z,_,j,l,k,w,small⟩ := short_jet (n := 0) (K := 1) ht hu (by simpa) num h b size len (by simp) (by simpa)
  obtain ⟨d,p,q,r⟩ := den j
  rw [Nat.eq_zero_of_le_zero k] at w small
  rw [pow_zero,mul_one,Nat.cast_one,one_mul] at small
  have low := integral_lower w p (show Zval (d * jet Finset.univ t c 0 (u j)) by
    rw [jet,Finset.mul_sum]
    apply Zval.sum
    intro i
    rw [pow_zero,mul_one,mul_left_comm]
    exact (z i).mul (r i))
  have bad := low.trans (mul_le_mul q small (abs_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.one_le_exp_iff] at bad
  linarith

end LogMatrix
end FeedbackProof
end
