module

public import FeedbackRates.Proofs.Levels

/-!
# Two contractions whose images cover the interval between their fixed points

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {K : ℕ} {θ x y : ℝ}

structure Overlap (m K : ℕ) where
  θ : ℝ
  x : ℝ
  y : ℝ
  len : ℕ
  half : 1/2 < θ
  lt : θ < 1
  px : 0 < x
  xy : x < y
  step : ∀ t ∈ Icc x y, ∃ (s : ℝ) (w : Word m), s ∈ Icc x y ∧ w.length = len ∧
    ∀ z, act K w z = θ*(z-s)+t

theorem overlap_step (h : 1/2 < θ) (lt : θ < 1) (xy : x < y) (t : ℝ) (ht : t ∈ Icc x y) :
    ∃ a ∈ ({x,y} : Set ℝ), ∃ s ∈ Icc x y, θ*s+(1-θ)*a = t := by
  have p : 0 < θ := by linarith
  rcases le_total t (θ*y+(1-θ)*x) with b|b
  · refine ⟨x,by simp,(t-(1-θ)*x)/θ,⟨?_,?_⟩,?_⟩
    · rw [le_div_iff₀ p]; linarith [ht.1]
    · rw [div_le_iff₀ p]; linarith
    rw [mul_div_cancel₀ _ p.ne']; ring
  refine ⟨y,by simp,(t-(1-θ)*y)/θ,⟨?_,?_⟩,?_⟩
  · rw [le_div_iff₀ p]; nlinarith
  · rw [div_le_iff₀ p]; linarith [ht.2]
  rw [mul_div_cancel₀ _ p.ne']; ring

theorem overlap_exists (hm : 2 ≤ m) (hk : admissibleK m K) : Nonempty (Overlap m K) := by
  obtain ⟨-,_,ha,pb,hb⟩ := affine_params hm hk
  let a := (m:ℝ)*K
  let b := (m:ℝ)/K
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (sq_nonneg b) (pow_lt_one₀ pb.le hb (by decide : (2:ℕ) ≠ 0))).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨u,v,le,e⟩ := scale_dense ha pb hb (slope_irrat hm hk) zero_lt_one
    (by norm_num : (0:ℝ) < 3/4) (by norm_num : (0:ℝ) < 1/4) N
  let θ := b^(2*v)*a^u
  rw [one_mul,abs_lt] at e
  change - (1/4:ℝ) < θ - 3/4 ∧ θ - 3/4 < 1/4 at e
  have ht : 1/2 < θ := by linarith
  have lt : θ < 1 := by linarith
  have bv : b^(2*v) < 1/2 := by rw [pow_mul]; exact hN v le
  have bp : 0 < b^(2*v) := pow_pos pb _
  have ap : 1 < a^u := by
    by_contra! l
    exact ht.not_ge ((mul_le_of_le_one_right bp.le l).trans bv.le)
  let c := (a^u-1)/(a-1)
  have pc : 0 < c := div_pos (sub_pos.mpr ap) (sub_pos.mpr ha)
  let y := c/(1-θ)
  let x := b^(2*v)*y
  have py : 0 < y := div_pos pc (sub_pos.mpr lt)
  have xy : x < y := mul_lt_of_lt_one_left py (by linarith)
  refine ⟨θ,x,y,u+2*v,ht,lt,mul_pos bp py,xy,?_⟩
  intro t h
  obtain ⟨d,hd,s,hs,eq⟩ := overlap_step ht lt xy t h
  rcases hd with rfl|hd
  · refine ⟨s,adjustWord hm u v,hs,by simp [adjustWord],fun z => ?_⟩
    rw [act_adjust hm hk]
    have f : (1-θ)*x = b^(2*v)*(a^u-1)/(a-1) := by
      unfold x y c
      field_simp
    rw [f] at eq
    change θ*z + b^(2*v)*(a^u-1)/(a-1) = _
    linarith
  have dy : d = y := hd
  rw [dy,show (1-θ)*y = c from mul_div_cancel₀ _ (sub_pos.mpr lt).ne'] at eq
  refine ⟨s,List.replicate (2*v) (lo hm) ++ List.replicate u (hi hm),hs,
    by simp [add_comm],fun z => ?_⟩
  rw [act_append,act_low_pow,act_high_pow hm hk,(even_two_mul _).neg_pow]
  change a^u*(b^(2*v)*z) + c = _
  rw [← mul_assoc,mul_comm (a^u)]
  change θ*z + c = _
  linarith

namespace Overlap

theorem run (O : Overlap m K) (l : ℕ) (t : ℝ) (ht : t ∈ Icc O.x O.y) :
    ∃ (s : ℝ) (w : Word m), s ∈ Icc O.x O.y ∧ w.length = l*O.len ∧
      ∀ z, act K w z = O.θ^l*(z-s)+t := by
  induction l generalizing t with
  | zero => exact ⟨t,[],ht,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨r,v,hr,lv,ev⟩ := O.step t ht
    obtain ⟨s,w,hs,lw,ew⟩ := ih r hr
    refine ⟨s,w ++ v,hs,by rw [List.length_append,lw,lv,add_mul,one_mul],fun z => ?_⟩
    rw [act_append,ev,ew,pow_succ]
    ring

end Overlap
end FeedbackProof
end
