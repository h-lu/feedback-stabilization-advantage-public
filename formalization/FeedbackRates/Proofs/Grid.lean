module

public import FeedbackRates.Proofs.Powers

/-!
# Small steps on a rational grid of lift exponents

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Lift
variable {K N n : ℕ} {p r u t z : ℝ} {f : Vec m}

theorem grid_tendsto (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ => (⌊p*n⌋₊:ℝ)/n) atTop (𝓝 p) := by
  have b : Tendsto (fun n : ℕ => p-1/(n:ℝ)) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.const_sub p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),sub_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    linarith [Nat.lt_floor_add_one (p*n)]
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (Nat.floor_le (by positivity))

theorem grid_near [NeZero m] (h : Crosses f) (hp : p ∈ Icc (0:ℝ) 1)
    (b : F (lift f p) < r) (hz : 1 < z) :
    ∃ (n j : ℕ) (g : Vec m), 0 < n ∧ j ≤ n ∧ Crosses g ∧ Perfect g n ∧
      F (lift g ((j:ℝ)/n)) < r ∧ ∀ i, |g i|^(-(1:ℝ)/n) ≤ z := by
  have ev := (((continuous_F h.1).tendsto p).comp (grid_tendsto hp.1)).eventually_lt_const b
  have zero : Tendsto (fun n : ℕ => -(1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have steps : ∀ᶠ n : ℕ in atTop, ∀ i, |f i|^(-(1:ℝ)/n) < z := by
    apply eventually_all.mpr
    intro i
    apply ((tendsto_const_nhds (x := |f i|)).rpow zero (Or.inl (abs_ne_zero.mpr (h.1 i)))).eventually_lt_const
    simpa using hz
  obtain ⟨n,pn,u,v⟩ := ((eventually_gt_atTop 0).and (ev.and steps)).exists
  have close : ∀ᶠ g in 𝓝 f, ∀ i, |g i|^(-(1:ℝ)/n) < z := by
    apply eventually_all.mpr
    intro i
    have e : ContinuousAt (fun g : Vec m => |g i|^(-(1:ℝ)/n)) f :=
      (continuous_apply i).continuousAt.abs.rpow_const (Or.inl (abs_ne_zero.mpr (h.1 i)))
    exact e.eventually_lt_const (v i)
  obtain ⟨g,pg,⟨hg,bg⟩,ct⟩ := dense_perfect pn h.1 _ ((stable h u).and close)
  have l : (⌊p*n⌋₊:ℝ) ≤ n :=
    (Nat.floor_le (mul_nonneg hp.1 (Nat.cast_nonneg n))).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp.2)
  exact ⟨n,_,g,pn,by exact_mod_cast l,hg,pg,bg,fun i => (ct i).le⟩


theorem cross_grid [NeZero m] (h : Crosses f) {j : ℕ}
    (j₁ : j ≤ n) (b : F (lift f ((j:ℝ)/n)) < r)
    (r₁ : r ≤ 1) (hz : 1 < z) (steps : ∀ i, |f i|^(-(1:ℝ)/n) ≤ z) :
    ∃ a ≤ n, r/z ≤ F (lift f ((a:ℝ)/n)) ∧ F (lift f ((a:ℝ)/n)) < r := by
  let g (l : ℕ) := F (lift f ((l:ℝ)/n))
  classical
  have ex : ∃ a : ℕ, g a < r := ⟨j,b⟩
  let a := Nat.find ex
  have le : a ≤ n := (Nat.find_min' ex (show g j < r from b)).trans j₁
  have w : g a < r := Nat.find_spec ex
  refine ⟨a,le,?_,w⟩
  have nz : a ≠ 0 := by
    intro e
    rw [e] at w
    simp [g,at_zero h,not_lt_of_ge r₁] at w
  have prev : r ≤ g (a-1) := le_of_not_gt (Nat.find_min ex (show a-1 < a by omega))
  have cmp : g (a-1) ≤ z*g a := by
    refine (factor_bound (A := lift f ((a:ℝ)/n)) (B := lift f (((a-1:ℕ):ℝ)/n))
      (zero_lt_one.trans hz) ?_).1
    intro i
    refine ⟨|f i|^(-(1:ℝ)/n),by rw [abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (h.1 i)) _)]; exact steps i,?_⟩
    rw [compare h.1 _ ((a:ℝ)/n),Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one,
      show ((a:ℝ)-1)/n-a/n = -1/n by ring]
  rw [div_le_iff₀ (zero_lt_one.trans hz),mul_comm]
  exact prev.trans cmp


theorem rational_path (hm : 2 ≤ m) (ht : t ∈ Ico (1:ℝ) m) {ε : ℝ} (pe : 0 < ε) :
    ∃ A : Family m 2, Function.Injective A ∧ regular A ∧ upper A ∧ L A = 1 ∧ rational A ∧
      dist t (1/F A) < ε := by
  let : NeZero m := ⟨by omega⟩
  have pt := zero_lt_one.trans_le ht.1
  obtain ⟨K,hk,b⟩ := lifts_small hm (one_div_lt_one_div_of_lt pt ht.2)
  let z := (t+ε/2)/t
  have hz : 1 < z := (one_lt_div pt).mpr (by linarith)
  obtain ⟨pl,lt⟩ := tilt_bounds hm hk
  obtain ⟨n,j,f,pn,l,h,g,u,s⟩ := grid_near (crosses hm hk)
    (show tilt m K ∈ Icc (0:ℝ) 1 from ⟨pl.le,by linarith⟩) b hz
  obtain ⟨a,le,y,v⟩ := cross_grid h l u ((div_le_one pt).mpr ht.1) hz s
  have hp : (a:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast le)⟩
  have e := common h hp
  have pF := positive_F (zero_lt_one.trans_eq e.symm)
  refine ⟨_,injective h.1 _,reg h.1 _,tr _ _,e,rational_at pn g _,?_⟩
  rw [Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr ((lt_one_div pt pF).mpr v))]
  have eq : (1/t)/z = 1/(t+ε/2) := by unfold z; field_simp
  rw [eq] at y
  linarith [(one_div_le pF (by positivity : 0 < t+ε/2)).mpr y]

theorem rational_unit (hm : 2 ≤ m) (hr : 1/Real.sqrt m < r) :
    ∃ A : Family m 2, Function.Injective A ∧ rational A ∧ unimod A ∧ L A = 1 ∧ F A < r := by
  let : NeZero m := ⟨by omega⟩
  let := large_ne hm
  obtain ⟨K,hk,b⟩ := (large_ok.and ((along.mp (prove_affineLimits m hm).2.1).eventually_lt_const hr)).exists
  have c := crosses hm hk
  obtain ⟨g,hg,cg,d⟩ := dense_perfect (by decide : 0 < 2) c.1 _ (stable c (p := 1/2) b)
  exact ⟨_,injective cg.1 _,by simpa using rational_at (by decide : 0 < 2) hg 1,
    normal cg.1,common cg ⟨by norm_num,by norm_num⟩,d⟩

end Lift
end FeedbackProof
end
