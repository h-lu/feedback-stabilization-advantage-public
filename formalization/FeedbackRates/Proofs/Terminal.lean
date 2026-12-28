module

public import FeedbackRates.Proofs.Weighted

/-!
# Terminal values, lengths and multipliers of the steering words

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Steer
open Net
variable {K N h n : ℕ} {R M C B D η ε L l s a b : ℝ}

theorem slope_lower (hm : 2 ≤ m) (hk : admissibleK m K) (i : Fin m) :
    (m:ℝ)/K ≤ |slope m K i| := by
  obtain ⟨p,k,a,b,c⟩ := affine_params hm hk
  unfold slope
  split_ifs
  · rw [neg_div,abs_neg,abs_of_pos b]
  · rw [abs_of_pos (zero_lt_one.trans a)]
    exact (c.trans a).le
  rw [abs_of_pos (zero_lt_one.trans p)]
  exact (c.trans p).le

theorem mult_lower (hm : 2 ≤ m) (hk : admissibleK m K) (w : Word m) :
    ((m:ℝ)/K)^w.length ≤ |multiplier K w| := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons,pow_succ',mult_cons,abs_mul]
    exact mul_le_mul (slope_lower hm hk i) ih (by positivity) (abs_nonneg _)

theorem terminal (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h)
    (pr : 2 ≤ R) (eq : (m:ℝ)^n = R)
    (x : Vec N) (hx : ∀ i, x i ∈ preimages m K h n) :
    ∃ w : Word m, w.length = n*N ∧ multiplier K w = R^N ∧
      ∀ t, act K w t = R^N*(t-pay R x) := by
  have p : 0 < R := by linarith
  induction N with
  | zero => exact ⟨[],by simp [pay]⟩
  | succ N ih =>
    obtain ⟨u,lu,mu,bu⟩ := (pre_info hm hk bh (hx 0)).2.2
    obtain ⟨w,lw,mw,bw⟩ := ih _ (fun i => hx i.succ)
    rw [eq] at mu
    refine ⟨u ++ w,by simp [lu,lw,mul_add,add_comm],by rw [mult_append,mu,mw,pow_succ'],fun t => ?_⟩
    rw [act_append,bw,bu,eq,pow_succ,pay_cons (x := x)]
    field_simp
    ring

def closeCost (M C B : ℝ) (k : ℕ) :=
  2*(2*(M+C+k*3*M+1) + (k+1:ℝ)*B)

theorem close (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h)
    (pr : 2 ≤ R) (eq : (m:ℝ)^n = R) (pe : 0 < η) (e : η ≤ 1)
    (pm : 2 ≤ M) (pc : 1 ≤ C)
    (Z : Fin N → Set ℝ) (β : Vec k) {r c t : ℝ} (hr : r ∈ Icc (1/2) 2)
    (hc : |c| ≤ (k+1:ℝ)*B) (p : family m K R Z β r c L)
    (a : Vec N) (ha : ∀ j, |a j| ≤ M+C+k*3*M+1)
    (ap : ∀ j, approximates
      (differences (preimages m K h n) (digitsAt m K R j.val) (Z j) β) (a j) η R)
    {D₀ : ℕ} (reach : ∀ u : ℝ, u ∈ Icc (-closeCost M C B k) (closeCost M C B k) →
      ∃ w : Word m, twoLetters w ∧ w.length ≤ D₀ ∧ |act K w t-u| < η/16) :
    ∃ w : Word m, act K w t ∈ Icc (-1 : ℝ) 1 ∧
      (((m:ℝ)/K)^D₀ / 2)* (m:ℝ)^(n*N) ≤ |multiplier K w| ∧ n*N ≤ w.length ∧
      (w.length:ℝ) ≤ n*N+L+D₀ := by
  obtain ⟨l,u⟩ := hr
  have pos : 0 < r := by linarith
  have pb := pay_bound pr (by positivity) a ha
  let f := (pay R a-c)/r
  have hf : f ∈ Icc (-closeCost M C B k) (closeCost M C B k) := by
    apply abs_le.mp
    rw [show f = (pay R a-c)/r from rfl,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    unfold closeCost
    have bs := (abs_sub _ _).trans (add_le_add pb hc)
    nlinarith [abs_nonneg (pay R a - c)]
  obtain ⟨g,_,lg,bg⟩ := reach f hf
  have start : |r*act K g t+c-pay R a| ≤ η/8 := by
    rw [show r*act K g t+c-pay R a = r*(act K g t-f) by unfold f; field_simp; ring,
      abs_mul,abs_of_pos pos]
    nlinarith
  obtain ⟨v,hv,bv⟩ := round_all pr pe _ _ ap _ start
  change ∀ i, ∃ x ∈ preimages m K h n, ∃ z ∈ Z i, ∃ y : Vec k,
    (∀ j, y j ∈ digitsAt m K R i.val) ∧ v i = x - (z + ∑ j, β j*y j) at hv
  choose x hx z hz y hy ev using hv
  obtain ⟨w,lw,bw⟩ := p z y hz hy
  obtain ⟨u,lu,mu,bu⟩ := terminal hm hk bh pr eq x hx
  have mw : multiplier K w = r := by
    have b := act_linear K w 1 0
    rw [bw,bw] at b
    linarith
  refine ⟨(g ++ w) ++ u,?_,?_,by rw [List.length_append,lu]; omega,?_⟩
  · rw [act_append,act_append,bu,bw]
    apply abs_le.mp
    have ev' : pay R v = pay R x - pay R (fun j => z j + ∑ i, β i*y j i) := by
      simp only [pay,ev,mul_sub,Finset.sum_sub_distrib]
    rw [ev'] at bv
    convert bv.trans (by linarith : η/8 ≤ 1) using 2
    ring
  · have pr' : 0 < R := by linarith
    obtain ⟨_,_,_,b,hb⟩ := affine_params hm hk
    rw [mult_append,mult_append,mw,mu,abs_mul,abs_mul,abs_of_pos pos,
      abs_of_pos (by positivity : 0 < R^N),pow_mul,eq]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_eq_mul_one_div]
    exact mul_le_mul ((pow_le_pow_of_le_one b.le hb.le lg).trans (mult_lower hm hk g)) l
      (by norm_num) (abs_nonneg _)
  rw [List.length_append,List.length_append,lu]
  push_cast
  linarith [show (g.length:ℝ) ≤ D₀ from by exact_mod_cast lg]

end Steer
end FeedbackProof
end
