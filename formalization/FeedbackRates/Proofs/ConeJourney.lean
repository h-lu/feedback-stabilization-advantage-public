module

public import FeedbackRates.Proofs.ConeSample

/-!
# Limiting rates and the size of the small parameters on a subsequence

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

variable {U V : ℕ → Beam} {α θ : ℝ}

theorem cost_limit (t : Tendsto (fun n => (U n).slope) atTop (𝓝 (nu a b))) (r s : ℝ) :
    Tendsto (fun n => (U n).cost r s) atTop (𝓝 (rate a b r s)) :=
  (tendsto_const_nhds.add (t.mul_const (log r))).neg

theorem eventually_decay (t : Tendsto (fun n => (U n).slope) atTop (𝓝 (nu a b)))
    (h : seriesData a b r s) (m : c < rate a b r s) :
    ∀ᶠ n in atTop, (U n).Decays a b r s c := by
  have f := cost_limit t r s
  have g := f.sub ((t.const_sub (nu a b)).mul_const (log a))
  rw [sub_self,zero_mul,sub_zero] at g
  filter_upwards [f.eventually (le_mem_nhds m),g.eventually (le_mem_nhds m)] with n k l
  constructor
  · rw [(U n).base_exp h,Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left k (U n).positive.le
  rw [(U n).full_exp h,Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left l (U n).positive.le

def observe (a b r s : ℝ) (U V : ℕ → Beam) := fun n => sample a b r s (U n) (V n)

structure Journey (a b r s c ε : ℝ) (U V : ℕ → Beam) : Prop where
  data : seriesData a b r s
  frame : ∀ n, Frame (nu a b) 1 (U n) (V n)
  g : Tendsto (fun n => ((U n).q:ℝ)) atTop atTop
  k : Tendsto (fun n => ((V n).q:ℝ)) atTop atTop
  pos : 0 < c
  less : 2*c < rate a b r s
  eps : 0 < ε
  one : ε ≤ 1
  low : ∀ᶠ n in atTop, ε ≤ (U n).aspect (V n)

namespace Journey
variable (j : Journey a b r s c ε U V)
include j

theorem first : Tendsto (fun n => (U n).slope) atTop (𝓝 (nu a b)) :=
  slope_limit (fun n => (j.frame n).small) j.g

theorem second : Tendsto (fun n => (V n).slope) atTop (𝓝 (nu a b)) :=
  slope_limit (fun n => (j.frame n).flip.small) j.k

theorem pair :
    ∀ᶠ n in atTop, (U n).Decays a b r s (2*c) ∧ (V n).Decays a b r s (2*c) :=
  (eventually_decay j.first j.data j.less).and (eventually_decay j.second j.data j.less)

theorem tiny : Tendsto (fun n => (observe a b r s U V n).t) atTop (𝓝 0) := by
  have t : Tendsto (fun n => (V n).magnitude (nu a b)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (j.frame n).flip.positive.le)
      (fun n => (le_div_iff₀' (U n).positive).mpr (j.frame n).flip.bound.le)
      (tendsto_const_nhds.div_atTop j.g)
  simpa only [observe,sample,zero_mul] using t.mul_const (log a)

theorem size (p : 0 < α) (q : 0 < θ)
    (t : Tendsto (fun n => (U n).tilt (V n) (nu a b)) atTop (𝓝 α))
    (w : Tendsto (fun n => (U n).aspect (V n)) atTop (𝓝 θ)) :
    ∃ τ > (0:ℝ), Tendsto (fun n => (observe a b r s U V n).q * (observe a b r s U V n).t)
      atTop (𝓝 τ) := by
  have l : 0 < 1 + θ*α := by positivity
  refine ⟨(1 + θ*α)⁻¹ * log a,mul_pos (inv_pos.mpr l) (Real.log_pos j.data.a1),?_⟩
  apply ((((w.mul t).const_add 1).inv₀ l.ne').mul_const (log a)).congr
  intro n
  simp only [observe,sample,← mul_assoc,← (j.frame n).inverse_size]

theorem small_W :
    Tendsto (fun n => (observe a b r s U V n).remainder) atTop (𝓝 0) := by
  apply Fast.lim (q := fun n => ((V n).q:ℝ))
  apply ((Fast.decay j.k j.pos).mul (tendsto_const_nhds (x := factor c))).of_le
  filter_upwards [j.pair] with n t
  have k := W_pos j.data (j.frame n) (layer_sum j.data (j.frame n) j.pos t.1 t.2)
  exact (abs_of_pos k).le.trans ((W_small j.data (j.frame n) j.pos t.1 t.2).trans (le_abs_self _))

end Journey

end Cone
end FeedbackProof
end
