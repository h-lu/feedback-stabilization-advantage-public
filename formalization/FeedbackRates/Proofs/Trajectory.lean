module

public import FeedbackRates.Proofs.Projection
public import FeedbackRates.Proofs.Directions

/-!
# Exponential separation forces contraction along a prefix

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Plane
open Real (exp log)
variable {B : Family m 2} {c b : Vec m} {s t u r a h D ε δ : ℝ} {w v : Word m} {x : Vec 2} {n : ℕ}

variable {C U : ℝ} {σ : ℕ → Fin m}

theorem ratio_growth (g : unimod B) (hx : eucl x = 1) (pa : 0 < a) (a₁ : a ≤ 1)
    (b : ∀ᶠ n in atTop, a^n ≤ eucl ((prod B (first σ n)).mulVec x)) :
    ∃ C U : ℝ, ∀ᶠ n : ℕ in atTop, ratio (prod B (first σ n)) x * (a^2)^n ≤ C+n*U := by
  obtain ⟨N,v⟩ := eventually_atTop.mp b
  let M := sSup (Set.range fun i => op eucl (B i))
  let z (n : ℕ) := prod B (first σ n)
  have p (n) : 0 < eucl ((z n).mulVec x) := dir_pos g hx _
  have step (n : ℕ) (hn : N ≤ n) :
      ratio (z (n+1)) x * (a^2)^(n+1) ≤ ratio (z n) x * (a^2)^n + M*a := by
    have h := p (n+1)
    have e : z (n+1) = B (σ n) * z n := first_step _ _ _
    rw [e] at h
    have t := projection (unimod_prod g _) hx (p n) h
    rw [← e] at t
    apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (a^2)^(n+1))).trans
    rw [add_mul]
    apply add_le_add
    · have proj : 0 ≤ ratio (z n) x := div_nonneg (eucl_norm.op_nn _) (p n).le
      rw [pow_succ]
      apply mul_le_mul_of_nonneg_left _ proj
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ pa.le a₁)
    have l : op eucl (B (σ n)) ≤ M :=
      le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self _)
    have pm := (eucl_norm.op_nn _).trans l
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (p n) (p (n+1)))]
    calc
      _ ≤ M*(a^2)^(n+1) := mul_le_mul_of_nonneg_right l (by positivity)
      _ = M*a * (a^n*a^(n+1)) := by rw [pow_succ (a^2),pow_succ a n,← pow_mul,Nat.mul_comm 2,pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (v n hn) (v (n+1) (by omega))
        (by positivity) (p n).le) (by positivity)
  refine ⟨ratio (z N) x * (a^2)^N - N*(M*a),M*a,?_⟩
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ?_⟩
  change ratio (z n) x * (a^2)^n ≤ _
  induction n,hn using Nat.le_induction with
  | base => linarith
  | succ n h ih =>
    push_cast
    linarith [step n h]

theorem overpower (pr : 0 < r) (lt : r < s) (C U : ℝ) :
    ∀ᶠ n : ℕ in atTop, (C+n*U)*r^n < s^n := by
  have ps := pr.trans lt
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg pr.le ps.le) ((div_lt_one ps).mpr lt)
  have b := tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg pr.le ps.le) ((div_lt_one ps).mpr lt)
  have lim : Tendsto (fun n : ℕ => (C+n*U)*(r/s)^n) atTop (𝓝 0) := by
    convert (t.const_mul C).add (b.const_mul U) using 1
    · ext n
      simp only [pow_one]; ring
    simp
  filter_upwards [lim.eventually_lt_const zero_lt_one] with n hn
  rwa [div_pow,← mul_div_assoc,div_lt_one (pow_pos ps _)] at hn

theorem prefix_ratio [NeZero m] (g : unimod B) (hx : eucl x = 1) (c : Vec m)
    (w : Word m) : L (scale B c)^w.length ≤
      ratio (prod B w) x * eucl ((prod (scale B c) w).mulVec x) := by
  apply (L_pow _ eucl_norm _).trans_eq
  rw [prod_scale,Matrix.smul_mulVec,eucl_norm.smul,eucl_norm.op_smul,ratio,
    mul_comm _ (eucl _),← mul_assoc,div_mul_cancel₀ _ (dir_pos g hx w).ne',mul_comm]

theorem separated_prefix [NeZero m] (g : unimod B) (hx : eucl x = 1)
    (lo : log (F (scale B c)) < t) (hi : t < log (L (scale B c))) :
    ∃ w : Word m, w ≠ [] ∧ directional B x w < (t-log (L (scale B c)))/2*w.length ∧
      cost c w+directional B x w < t*w.length := by
  let A := scale B c
  let a := exp ((t-log (L A))/2)
  have p := L_pos g c
  have pa : 0 < a := Real.exp_pos _
  have a₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (by unfold A; linarith)
  have eq : L A*a^2 = exp t := by
    unfold a
    rw [sq,← Real.exp_add,show _ / 2 + _ / 2 = t - log (L A) from add_halves _,
      Real.exp_sub,Real.exp_log p,mul_div_cancel₀ _ p.ne']
  obtain ⟨r,⟨pr,lt⟩,C,pc,b⟩ := uniform_below eucl_norm ((Real.log_lt_iff_lt_exp (F_pos g c)).mp lo)
  obtain ⟨σ,v⟩ := b x
  have upper (n : ℕ) : eucl ((prod A (first σ n)).mulVec x) ≤ C*r^n := by
    simpa [hx] using v n
  by_contra! h
  have lower : ∀ᶠ n : ℕ in atTop, a^n ≤ eucl ((prod B (first σ n)).mulVec x) := by
    filter_upwards [geometric_lt pr.le lt C,eventually_gt_atTop 0] with n b' pn
    have f := (upper n).trans_lt b'
    unfold A at f
    rw [scaled_dir g _ hx,← Real.exp_nat_mul,Real.exp_lt_exp,mul_comm (n:ℝ)] at f
    have dn := le_of_not_gt fun u => (h (first σ n) (ne_first _ pn) u).not_gt
      (by simpa only [length_first] using f)
    rw [length_first,directional,mul_comm _ (n:ℝ)] at dn
    rw [show a = exp ((t-log (L A))/2) from rfl,← Real.exp_nat_mul]
    exact (Real.exp_le_exp.mpr dn).trans_eq (Real.exp_log (dir_pos g hx _))
  obtain ⟨M,U,hb⟩ := ratio_growth g hx pa a₁ lower
  obtain ⟨n,hn,l⟩ := (hb.and (overpower pr lt (C*M) (C*U))).exists
  let P := prod B (first σ n)
  have b₁ := prefix_ratio g hx c (first σ n)
  rw [length_first] at b₁
  have pt : 0 ≤ ratio P x := div_nonneg (eucl_norm.op_nn _) (dir_pos g hx _).le
  apply l.not_ge
  calc
    _ = (L A)^n*(a^2)^n := by rw [← eq,mul_pow]
    _ ≤ ratio P x*(C*r^n)*(a^2)^n :=
      mul_le_mul_of_nonneg_right (b₁.trans (mul_le_mul_of_nonneg_left (upper n) pt)) (by positivity)
    _ = (ratio P x*(a^2)^n)*(C*r^n) := by ring
    _ ≤ (M+n*U)*(C*r^n) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

end Plane
end FeedbackProof
end
