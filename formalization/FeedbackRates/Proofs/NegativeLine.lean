module

public import FeedbackRates.Proofs.LineTest

/-!
# Steering the negative half-line while increasing the diagonal ratio

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Line
open Real (exp log)
open Tri
variable {A : Family m 2} {B : Family 2 2} {P Q : Mat 2} {i j : Fin m}
  {p q x y t s u v : ℝ} {r : Fin 2 → Vec k}

open Couple
variable {D a : ℝ} {w : Word 2}

theorem cycle_length (px : 1 < x) (py : y ∈ Ioo (0:ℝ) 1)
    (pq : 0 < q) (b : q ≤ D) (h : 2*x ≤ D) :
    ∃ n : ℕ, 1 ≤ (y*x^n)*q - 1 ∧ (y*x^n)*q - 1 ≤ D := by
  by_cases z : 2 ≤ y*q
  · exact ⟨0,by simpa using (show 1 ≤ y*q-1 by linarith),
      by simp only [pow_zero,mul_one]; nlinarith [py.2]⟩
  have pos := mul_pos py.1 pq
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near ((one_le_div pos).mpr (le_of_not_ge z)) px
  rw [le_div_iff₀ pos] at lo
  rw [div_lt_iff₀ pos] at hi
  refine ⟨n+1,by linarith only [hi],?_⟩
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right lo (by linarith : 0 ≤ x),h]

def reaches (B : Family 2 2) (s u a : ℝ) (w : Word 2) (q : ℝ) : Prop :=
  (prod (view B s u) w).mulVec (point (-a)) = prod B w 1 1 • point (-q)

theorem reaches.step (z : reaches B s u a w q) (g : regular B) (h : upper B) (i) :
    reaches B s u a (w ++ [i]) (newSlope (B i)*q - newOffset (B i) s u) ∧
      ratio B 0 1 (w ++ [i]) = newSlope (B i)*ratio B 0 1 w := by
  constructor
  · unfold reaches at *
    rw [prod_act,z,prod_append,prod_cons,prod_nil,Matrix.one_mul,prod_cons,prod_nil,
      Matrix.one_mul,Matrix.mulVec_smul,action g h,diagonal_mul (h i) (triangular_prod h w),
      smul_smul,mul_comm (prod B w 1 1),mul_neg,neg_sub,sub_eq_add_neg,add_comm]
  rw [ratio_append h]
  simp [ratio,newSlope]

theorem reaches.expand (z : reaches B s u a w q) (g : regular B) (h : upper B)
    (f : newOffset (B 0) s u = 0) (n : ℕ) :
    ∃ v : Word 2, reaches B s u a v (newSlope (B 0)^n*q) ∧
      ratio B 0 1 v = newSlope (B 0)^n * ratio B 0 1 w := by
  induction n with
  | zero => exact ⟨w,by simpa,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,hv'⟩ := ih
    obtain ⟨e,b⟩ := hv.step g h 0
    rw [f,sub_zero] at e
    exact ⟨v ++ [0],by rwa [pow_succ',mul_assoc],by rw [b,hv',pow_succ',mul_assoc]⟩

theorem reaches.cycle (z : reaches B s u a w q) (g : regular B) (h : upper B)
    (f : newOffset (B 0) s u = 0) (f' : newOffset (B 1) s u = 1)
    (px : 1 < newSlope (B 0)) (py : newSlope (B 1) ∈ Ioo (0:ℝ) 1)
    (pq : 0 < q) (b : q ≤ D) (hd : 2*newSlope (B 0) ≤ D) :
    ∃ v t l, reaches B s u a v t ∧ 1 ≤ t ∧ t ≤ D ∧
      0 < l ∧ t + 1 = l*q ∧ ratio B 0 1 v = l*ratio B 0 1 w := by
  obtain ⟨n,lo,hi⟩ := cycle_length px py pq b hd
  obtain ⟨v,e,r⟩ := z.expand g h f n
  obtain ⟨e',r'⟩ := e.step g h 1
  rw [f',← mul_assoc] at e'
  rw [r,← mul_assoc] at r'
  exact ⟨_,_,_,e',lo,hi,mul_pos py.1 (pow_pos (zero_lt_one.trans px) n),sub_add_cancel _ _,r'⟩

theorem many_cycles (g : regular B) (h : upper B)
    (f : newOffset (B 0) s u = 0) (f' : newOffset (B 1) s u = 1)
    (px : 1 < newSlope (B 0)) (py : newSlope (B 1) ∈ Ioo (0:ℝ) 1)
    (pa : 0 < a) (b : a ≤ D) (hd : 2*newSlope (B 0) ≤ D) (n : ℕ) :
    ∃ w q, reaches B s u a w q ∧ 0 < q ∧ q ≤ D ∧
      (n+D)*q ≤ a * ratio B 0 1 w * D ∧ n ≤ a * ratio B 0 1 w * D := by
  have pd := pa.trans_le b
  induction n with
  | zero =>
    refine ⟨[],a,by simp [reaches],pa,b,?_,?_⟩
    · simp [ratio,mul_comm]
    simp [ratio,(mul_pos pa pd).le]
  | succ n ih =>
    obtain ⟨w,q,z,pq,hq,m,_⟩ := ih
    obtain ⟨v,t,l,e,pt,ht,pl,e',r'⟩ := z.cycle g h f f' px py pq hq hd
    have grow : (n+D)*(t+1) ≤ a * ratio B 0 1 v * D := by
      rw [e',r']
      linarith only [mul_le_mul_of_nonneg_left m pl.le]
    refine ⟨v,t,e,zero_lt_one.trans_le pt,ht,?_,?_⟩ <;> push_cast
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    have ne := mul_nonneg (show 0 ≤ (n : ℝ) + D by positivity) (zero_lt_one.trans_le pt).le
    linarith

theorem contract_axis (g : regular B) (h : upper B) (c : crossing B)
    (py : newSlope (B 1) ∈ Ioo (0:ℝ) 1) : |B 1 0 0| < L B := by
  obtain ⟨p,z⟩ := meet (critical_cross g h c)
  have eq : ratio B 0 1 [1] = newSlope (B 1) := by simp [ratio,newSlope]
  have le := z.up (eq.symm ▸ py.1 : 0 < ratio B 0 1 [1]) (eq.symm ▸ py.2)
  rw [← abs_of_pos (show 0 < ratio B 0 1 [1] by rw [eq]; exact py.1)] at le
  simp only [factor,ratio,prod_cons,prod_nil,Matrix.one_mul,List.length_cons,List.length_nil,
    zero_add,pow_one,abs_div] at le
  have n := abs_pos' g h 1 1
  have pL := Plane.regular_L g
  field_simp at le
  exact le

theorem negative (g : regular B) (h : upper B) (c : crossing B)
    (f : newOffset (B 0) s u = 0) (f' : newOffset (B 1) s u = 1)
    (px : 1 < newSlope (B 0)) (py : newSlope (B 1) ∈ Ioo (0:ℝ) 1)
    (pa : 0 < a) : shrinks (view B s u) (L B) (point (-a)) := by
  obtain ⟨p,z⟩ := meet (critical_cross g h c)
  let D := max a (2 * newSlope (B 0))
  have b : a ≤ D := le_max_left _ _
  have pd := pa.trans_le b
  have hd : 1 ≤ D := by
    linarith [show 2 * newSlope (B 0) ≤ D from le_max_right _ _]
  have tend : Tendsto (fun t => exp (Couple.exponent B 0 1 * log t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop_of_neg z.range.2)
  intro ε pe
  obtain ⟨M,hM⟩ := eventually_atTop.1 (tend.eventually (gt_mem_nhds (div_pos pe pd)))
  obtain ⟨n,hn⟩ := exists_nat_gt (a*M*D)
  obtain ⟨w,q,e,pq,qD,_,v⟩ := many_cycles g h f f' px py pa b (le_max_right _ _) n
  have l := (mul_lt_mul_iff_right₀ pa).mp ((mul_lt_mul_iff_left₀ pd).mp (hn.trans_le v))
  have hq : ‖point (-q)‖ ≤ D := by
    apply (pi_norm_le_iff_of_nonneg pd.le).mpr
    intro i
    fin_cases i <;> simp [point,abs_of_pos pq,qD,hd]
  have lt : factor B 1 w < ε/D := by
    rw [z.balance]
    exact hM _ (l.le.trans (le_abs_self _))
  rw [factor,div_lt_iff₀ (pow_pos (Plane.regular_L g) _)] at lt
  refine ⟨w,?_⟩
  rw [show _ = _ from e,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right lt pd).trans_eq ?_)
  field_simp

end Line
end FeedbackProof
end
