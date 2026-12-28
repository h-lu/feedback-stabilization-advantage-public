module

public import FeedbackRates.Proofs.Steering

/-!
# A single steering overhead on every sufficiently large admissible parameter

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

open Real (log)

def slopeCost := 3 / log (3/2) + 2

def allowance := log 4 - 2*log (log 2) + log 1000 + 2*log 3

theorem stages_le {γ x : ℝ} (p : 0 < γ) (b : γ ≤ 1/2)
    (h : γ = log 2 / x) (px : 0 < x) (pL : 0 < L) (le : x ≤ 3*L)
    (h₁ : 1 ≤ log L) (h₂ : allowance ≤ log L) :
    (stages γ:ℝ)+1 ≤ slopeCost*log L := by
  have p2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have p3 := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  have d := delta_pos p
  have dn : delta γ ≤ 4 := by unfold delta; nlinarith
  have zp := Real.log_nonneg ((one_le_div d).mpr dn)
  have hceil := Nat.ceil_lt_add_one (div_nonneg zp p3.le)
  have hlog := Real.log_le_log px le
  rw [Real.log_mul (by norm_num) pL.ne'] at hlog
  have upper : log (4/delta γ) ≤ 3*log L := by
    rw [Real.log_div (by norm_num) d.ne',delta,Real.log_div (by positivity) (by norm_num),
      Real.log_pow,h,Real.log_div p2.ne' px.ne']
    unfold allowance at h₂
    push_cast
    linarith
  unfold stages slopeCost
  have b' := div_le_div_of_nonneg_right upper p3.le
  rw [add_mul,div_mul_eq_mul_div]
  linarith

theorem overhead_bound (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4)
    (lt : 4*log m ≤ log K) (h₁ : 1 ≤ log (log K)) (h₂ : allowance ≤ log (log K)) :
    0 ≤ overhead m K ∧
    overhead m K ≤ (log m*(3+6*slopeCost)+1)*log (log K)/log K := by
  obtain ⟨p,k,a,_,_⟩ := affine_params hm hk
  have pk := p.trans k
  have lm := Real.log_pos p
  have lk := Real.log_pos pk
  have pa := Real.log_pos a
  have pb := Real.log_pos ((one_lt_div (zero_lt_one.trans p)).mpr k)
  have pq := contraction_pos hm hk
  have ql := Real.log_pos ((one_lt_div pq).mpr (show contraction m K < 1 by linarith))
  have id : log (1/contraction m K) = 3*log K - 5*log m := by
    rw [one_div,Real.log_inv,contraction,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring
  have st := stages_le (exponent_pos hm hk q) (exponent_identity hm hk q).2
    rfl ql lk (by linarith) h₁ h₂
  have ba : log K ≤ log ((m:ℝ)*K) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have bb : log K ≤ 2*log ((K:ℝ)/m) := by
    rw [Real.log_div (by positivity) (by positivity)]
    linarith
  let t := stages (exponent m K)+1
  have ht : (t:ℝ) ≤ slopeCost * log (log K) := by simpa [t] using st
  have b₁ : 1/log ((K:ℝ)/m) ≤ 2/log K := by
    rw [div_le_div_iff₀ pb lk]
    linarith
  have b₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 5*(t:ℝ)) lk (by linarith : log K ≤ log (1/contraction m K))
  have b₃ := div_le_div_of_nonneg_left (by positivity : 0 ≤ (t:ℝ)+1) lk ba
  unfold overhead
  dsimp only
  refine ⟨by positivity,?_⟩
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b₁ b₂) b₃) lm.le) _).trans
  rw [← add_div,← add_div,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ lk.le
  linarith [mul_le_mul_of_nonneg_left ht lm.le,mul_le_mul_of_nonneg_left h₁ lm.le]

theorem uniform (hm : 2 ≤ m) :
    ∃ (C : ℝ) (K₀ : ℕ), 0 < C ∧ ∀ K ≥ K₀, admissibleK m K →
      0 ≤ overhead m K ∧ overhead m K ≤ C*log (log K)/log K ∧ steering m K (overhead m K) := by
  have lm := Real.log_pos (by exact_mod_cast (show 1 < m from hm) : 1 < (m:ℝ))
  have p3 := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have u := Real.tendsto_log_atTop.comp l
  have small := (tendsto_nhdsWithin_iff.mp (contraction_limit hm)).1.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨K₀,e⟩ := eventually_atTop.mp (small.and ((l.eventually (eventually_ge_atTop (4*log m))).and
    (u.eventually (eventually_ge_atTop (max 1 allowance)))))
  refine ⟨log m*(3+6*slopeCost)+1,K₀,by unfold slopeCost; positivity,fun K hK hk => ?_⟩
  obtain ⟨q,t,v⟩ := e _ hK
  obtain ⟨lb,ub⟩ := overhead_bound hm hk q t (max_le_iff.mp v).1 (max_le_iff.mp v).2
  exact ⟨lb,ub,main hm hk q⟩

end Steer
end FeedbackProof
end
