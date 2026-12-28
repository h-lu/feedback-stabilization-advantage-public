module

public import FeedbackRates.Proofs.Slabs

/-!
# A power lower bound on the second singular value

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d} {r a b h M : ℝ}

theorem eventually_exp {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n)
    (lim : Tendsto (fun n => root n (f n)) atTop (𝓝 a)) (p : 0 < b) (lt : a < b) :
    ∀ᶠ n in atTop, f n ≤ b^n := by
  filter_upwards [lim.eventually_lt_const lt,eventually_gt_atTop 0] with n bl hp
  exact ((root_lt (hn n) p.le hp).mp bl).le

theorem exp_bound {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n)
    (lim : Tendsto (fun n => root n (f n)) atTop (𝓝 a)) (p : 0 < b) (lt : a < b) :
    ∃ C ≥ (1:ℝ), ∀ n, f n ≤ C * b^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_exp hn lim p lt)
  obtain ⟨K,hK⟩ := ((Finset.range N).finite_toSet.image fun n => f n / b^n).bddAbove
  refine ⟨max 1 K,le_max_left _ _,fun n => ?_⟩
  by_cases e : n < N
  · exact (div_le_iff₀ (pow_pos p n)).mp
      (le_max_of_le_right (hK ⟨n,Finset.mem_range.mpr e,rfl⟩))
  exact (hN n (le_of_not_gt e)).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

def powerLoss (L r a : ℝ) := max 1 (Real.log (a/L) / Real.log (L/r))

theorem powerLoss_ge (L r a : ℝ) : 1 ≤ powerLoss L r a := le_max_left _ _

theorem powerLoss_bound {l : ℝ} (hr : 0 < r) (hl : r < l) (ha : 0 < a) :
    a / l ≤ (l / r) ^ powerLoss l r a := by
  have hp := hr.trans hl
  have hpos := Real.log_pos ((one_lt_div hr).mpr hl)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity)]
  exact (div_le_iff₀ hpos).mp (le_max_right _ _)

theorem scale_index {u v l C D : ℝ} {n j : ℕ} (hl : 0 < l) (hr : 0 < r)
    (h : l^(n+j) ≤ C * r^j * u + D * a^j * v)
    (hs : 2 * C * (u/l^n) < (l / r)^j) :
    l^n ≤ 2 * D * (a/l)^j * v := by
  rw [div_pow] at hs ⊢
  rw [pow_add] at h
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)] at hs
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem compression [NeZero m] [NeZero d] (p : 0 < L A)
    (hm : Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M)) (hM : L A ≤ M)
    (fr : F A < r) (rl : r < L A) (ma : M < a) :
    ∃ C > 0, ∀ w : Word m,
      L A ^ w.length ≤ C * (op eucl (prod A w) / L A ^ w.length) ^ powerLoss (L A) r a *
        second (prod A w) := by
  have hr := (F_nn A).trans_lt fr
  have ha := (p.trans_le hM).trans ma
  obtain ⟨s,hs,C₀,hC₀,bc⟩ := uniform_below eucl_norm fr
  obtain ⟨D,hD,bd⟩ := exp_bound (fun n => (pow_nonneg (L_nn A) _).trans (maxOp_lb A n)) hm ha ma
  let C := max 1 C₀
  have cp : 1 ≤ C := le_max_left _ _
  have pc := zero_lt_one.trans_le cp
  have pd := zero_lt_one.trans_le hD
  let δ := powerLoss (L A) r a
  have dg : 0 ≤ δ := zero_le_one.trans (powerLoss_ge _ _ _)
  refine ⟨2 * D * (a/L A) * (2*C)^δ,by positivity, fun w => ?_⟩
  let u := op eucl (prod A w)
  let v := second (prod A w)
  let n := w.length
  have un : L A^n ≤ u := L_pow A eucl_norm w
  have pu := (pow_pos p _).trans_le un
  have large : 1 ≤ 2*C*(u/L A^n) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) cp)
      ((one_le_div (pow_pos p _)).mpr un)
  obtain ⟨k,hk,lk⟩ := exists_nat_pow_near large ((one_lt_div hr).mpr rl)
  let j := k + 1
  obtain ⟨y,hy,byQ⟩ := rank_estimate (prod A w)
  obtain ⟨σ,bσ⟩ := bc y
  let Q := prod A (first σ j)
  have firstTerm : eucl (Q.mulVec y) ≤ C * r^j * u :=
    (bσ j).trans (mul_le_mul (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ hs.1.le hs.2.le _) (pow_nonneg hs.1.le _) pc.le)
      hy (eucl_norm.nn _) (by positivity))
  have q : op eucl Q ≤ D * a^j :=
    ((maxOp_greatest A j).2 ⟨first σ j,length_first _ _,rfl⟩).trans (bd j)
  have h : L A^(n+j) ≤ C * r^j * u + D * a^j * v := by
    have aux := L_pow A eucl_norm (w ++ first σ j)
    rw [List.length_append,length_first,prod_append] at aux
    exact aux.trans ((byQ Q).trans (add_le_add firstTerm
      (mul_le_mul_of_nonneg_right q (second_nn _))))
  apply (scale_index p hr h lk).trans
  have ek : (a/L A)^k ≤ (2*C*(u/L A^n))^δ := by
    apply (pow_le_pow_left₀ (by positivity) (powerLoss_bound hr rl ha) k).trans
    rw [Real.rpow_pow_comm (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hk dg
  apply mul_le_mul_of_nonneg_right _ (second_nn _)
  change 2 * D * (a/L A)^(k+1) ≤ 2 * D * (a/L A) * (2*C)^δ * (u/L A^n)^δ
  rw [pow_succ',← mul_assoc, mul_assoc (2*D*(a/L A)), ← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left ek (by positivity)

theorem const_root {C : ℝ} (hc : 0 < C) :
    Tendsto (fun n => root n C) atTop (𝓝 1) := by
  have e : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [root,Real.rpow_zero] using
    (tendsto_const_nhds (x := C)).rpow e (Or.inl hc.ne')

theorem root_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    root n (x*y) = root n x * root n y := Real.mul_rpow hx hy

theorem root_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    root n (x/y) = root n x / root n y := Real.div_rpow hx hy _

theorem root_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (z : ℝ) :
    root n (x ^ z) = root n x ^ z := by
  rw [root,root,← Real.rpow_mul hx,← Real.rpow_mul hx,mul_comm z]

theorem second_sequence [NeZero m] [NeZero d] (p : 0 < L A) (f : F A < L A)
    (w : ℕ → Word m) (ln : Tendsto (fun j => (w j).length) atTop atTop)
    (lu : Tendsto (fun j => root (w j).length (op eucl (prod A (w j)))) atTop (𝓝 (L A))) :
    Tendsto (fun j => root (w j).length (second (prod A (w j)))) atTop (𝓝 (L A)) := by
  obtain ⟨r,fr,rl⟩ := exists_between f
  obtain ⟨M,hm,mL⟩ := maxOp_limit A
  obtain ⟨a,ma⟩ := exists_gt M
  obtain ⟨C,hC,b⟩ := compression p hm mL fr rl ma
  let n := fun j => (w j).length
  let u := fun j => op eucl (prod A (w j))
  let D := powerLoss (L A) r a
  have c : Tendsto (fun j => root (n j) C * (root (n j) (u j) / L A)^D) atTop (𝓝 1) := by
    simpa only [u,n,Function.comp_apply,div_self p.ne',Real.one_rpow,mul_one] using
      ((const_root hC).comp ln).mul ((lu.div_const (L A)).rpow_const
        (p := D) (Or.inl (div_pos p p).ne'))
  have t := (tendsto_const_nhds (x := L A)).div c one_ne_zero
  rw [div_one] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t lu _ (Eventually.of_forall fun j =>
    root_le_root (second_nn _) (second_le _) _)
  filter_upwards [ln.eventually (eventually_gt_atTop 0)] with j hj
  have hp : 0 < u j := (pow_pos p _).trans_le (L_pow A eucl_norm _)
  have rpos : 0 < root (n j) (u j) := Real.rpow_pos_of_pos hp _
  have cpos : 0 < root (n j) C := Real.rpow_pos_of_pos hC _
  apply (div_le_iff₀ (by positivity : 0 < root (n j) C * (root (n j) (u j) / L A)^D)).mpr
  rw [mul_comm (root (n j) (second _))]
  have t' := root_le_root (pow_nonneg p.le _) (b (w j)) (n j)
  change 0 < n j at hj
  change root (n j) (L A ^ n j) ≤ root (n j) (C * (u j / L A ^ n j)^D * second _) at t'
  rw [root_mul (by positivity) (second_nn _),root_mul hC.le (by positivity),
    root_rpow (by positivity),root_div hp.le (by positivity),root_pow p.le hj] at t'
  exact t'

theorem prove_secondLimit :
  ∀ (m d : ℕ), 0 < m → 2 ≤ d → ∀ A : Family m d, 0 < L A → F A < L A →
    ∀ w : ℕ → Word m, Tendsto (fun j => (w j).length) atTop atTop →
    Tendsto (fun j => root (w j).length (op eucl (prod A (w j)))) atTop (𝓝 (L A)) →
    Tendsto (fun j => root (w j).length (second (prod A (w j)))) atTop (𝓝 (L A)) := by
  intro m d hm hd A p f
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨by omega⟩
  exact second_sequence p f

end FeedbackProof
end
