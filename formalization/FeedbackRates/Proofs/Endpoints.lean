module

public import FeedbackRates.Proofs.Volume

/-!
# Zero, strict endpoints, and near equality as the dimension varies

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

theorem scalar_equal [NeZero m] (A : Family m 1) : F A = L A :=
  rank_one_word A [] (by simp [prod,Matrix.rank_one])

variable {A : Family m d} {M : ℝ}

theorem equality_at_zero [NeZero m] [NeZero d] (z : L A = 0) : F A = 0 :=
  ((F_le_L A).trans z.le).antisymm (F_nn A)

theorem positive_F [NeZero m] [NeZero d] (p : 0 < L A) : 0 < F A := by
  have hd : 1 ≤ d := NeZero.pos d
  rcases hd.eq_or_lt with e|e
  · subst d
    rwa [scalar_equal]
  obtain ⟨h,_,_,_,one,_,_,b,_⟩ := prove_volumeBound m d (NeZero.pos _) e A p
  exact (div_pos p (zero_lt_one.trans_le one)).trans_le b

theorem strict_volume [NeZero m] [NeZero d] (p : 0 < L A) (f : F A < L A)
    (hm : Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M)) :
    let D := powerLoss (L A) (F A) M
    1 < (m : ℝ) ∧ L A ≤ M ∧ L A / F A ≤ (m:ℝ) ^ (D / (1+D)) ∧ L A / F A < m := by
  have hd : 1 ≤ d := NeZero.pos d
  rcases hd.eq_or_lt with e|e
  · subst d
    exact (f.ne (scalar_equal A)).elim
  obtain ⟨h,M',_,ht,one,le,lm,_,b⟩ := prove_volumeBound m d (NeZero.pos _) e A p
  have te := tendsto_nhds_unique ht hm
  subst M'
  obtain ⟨lb,gt⟩ := b f
  let D := powerLoss (L A) (F A) M
  have pd : 0 < D := zero_lt_one.trans_le (powerLoss_ge _ _ _)
  exact ⟨gt.trans_le le,lm,lb.trans (Real.rpow_le_rpow (zero_le_one.trans one) le
    (show 0 ≤ D/(1+D) by positivity)),
    (lb.trans_lt (Real.rpow_lt_self_of_one_lt gt
      (show D/(1+D) < 1 from (div_lt_one (by positivity)).mpr (by linarith)))).trans_le le⟩

theorem prove_strictEndpoint :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (F A = 0 ↔ L A = 0) ∧
    (0 < L A → 0 < F A ∧ 1 ≤ L A / F A ∧ (2 ≤ m → L A / F A < m)) ∧
    (m = 1 ∨ d = 1 → F A = L A) := by
  intro m d hm hd A
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨M,t,-⟩ := maxOp_limit A
  refine ⟨⟨fun z => ?_, equality_at_zero⟩, fun p => ?_, ?_⟩
  · exact (L_nn A).eq_or_lt.elim Eq.symm (fun p => ((positive_F p).ne' z).elim)
  · have pf := positive_F p
    refine ⟨pf,(one_le_div pf).mpr (F_le_L A),fun big => ?_⟩
    rcases (F_le_L A).eq_or_lt with e|f
    · rw [← e,div_self pf.ne']
      exact_mod_cast big
    exact (strict_volume p f t).2.2.2
  rintro (e|e)
  · apply (F_le_L A).eq_or_lt.elim id
    intro f
    have gt := (strict_volume ((F_nn A).trans_lt f) f t).1
    simp [e] at gt
  subst d
  exact scalar_equal A

theorem near_endpoint [NeZero m] [NeZero d] (p : 0 < L A)
    (t : Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M))
    (pm : 1 < (m:ℝ))
    (big : Real.log m / 2 < Real.log (L A / F A)) :
    let x := Real.log (L A / F A)
    0 < Real.log m - x ∧ x^2 ≤ Real.log (M / L A) * (Real.log m - x) ∧ L A ≤ M := by
  have pf := positive_F p
  have lm := Real.log_pos pm
  have xp : 0 < Real.log (L A / F A) := by linarith
  have f := (one_lt_div pf).mp ((Real.log_pos_iff (div_pos p pf).le).mp xp)
  obtain ⟨-,b,ub,lt⟩ := strict_volume p f t
  let x := Real.log (L A / F A)
  let D := powerLoss (L A) (F A) M
  have pd : 0 < D := zero_lt_one.trans_le (powerLoss_ge _ _ _)
  have bl := Real.log_le_log (div_pos p pf) ub
  rw [Real.log_rpow (zero_lt_one.trans pm),div_mul_eq_mul_div,
    le_div_iff₀ (show 0 < 1+D by positivity)] at bl
  have gap : 0 < Real.log m - x := sub_pos.mpr (Real.log_lt_log (div_pos p pf) lt)
  have xi : x ≤ D * (Real.log m - x) := by change x*(1+D) ≤ D*Real.log m at bl; linarith
  refine ⟨gap,?_,b⟩
  change x^2 ≤ Real.log (M / L A) * (Real.log m - x)
  change x ≤ max 1 (Real.log (M / L A)/x) * (Real.log m - x) at xi
  rw [max_mul_of_nonneg _ _ gap.le,le_max_iff] at xi
  rcases xi with e|e
  · change Real.log m / 2 < x at big
    linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ xp] at e
  simpa [sq] using e


theorem prove_largeAdvantage :
  ∀ m : ℕ, 2 ≤ m →
    (∀ d : ℕ, 2 ≤ d → ∀ (A : Family m d) (M : ℝ), 0 < L A →
      Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) →
      let x := Real.log (L A / F A)
      Real.log m / 2 < x → x ^ 2 / (Real.log m - x) ≤ Real.log (M / L A)) ∧
    (∀ (d : ℕ → ℕ) (A : (j : ℕ) → Family m (d j)) (M : ℕ → ℝ),
      (∀ j, 0 < d j ∧ 0 < L (A j) ∧
        Tendsto (fun n => root n (maxOp (A j) n)) atTop (𝓝 (M j))) →
      Tendsto (fun j => L (A j) / F (A j)) atTop (𝓝 (m : ℝ)) →
      Tendsto (fun j => M j / L (A j)) atTop atTop) := by
  intro m hm
  let : NeZero m := ⟨by omega⟩
  have pm : 1 < (m:ℝ) := by exact_mod_cast hm
  constructor
  · intro d hd A M p t x big
    let : NeZero d := ⟨by omega⟩
    obtain ⟨gap,b,-⟩ := near_endpoint p t pm big
    exact (div_le_iff₀ gap).mpr b
  intro d A M H lim
  let x := fun j => Real.log (L (A j) / F (A j))
  let y := Real.log (m:ℝ)
  have py : 0 < y := Real.log_pos pm
  have lx : Tendsto x atTop (𝓝 y) := lim.log (zero_lt_one.trans pm).ne'
  apply tendsto_atTop.2
  intro b
  have small := ((lx.const_sub y).const_mul b).eventually_lt (lx.pow 2)
    (by rw [sub_self,mul_zero]; positivity)
  filter_upwards [lx.eventually_const_lt (show y/2 < y by linarith),small] with j big e
  obtain ⟨pd,p,t⟩ := H j
  let : NeZero (d j) := ⟨pd.ne'⟩
  obtain ⟨gap,lb,ml⟩ := near_endpoint p t pm big
  have gt := (mul_lt_mul_iff_left₀ gap).mp (e.trans_le lb)
  exact gt.le.trans ((Real.log_le_sub_one_of_pos (div_pos (p.trans_le ml) p)).trans
    (sub_le_self _ zero_le_one))

end FeedbackProof
end
