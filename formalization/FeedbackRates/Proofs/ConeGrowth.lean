module

public import FeedbackRates.Proofs.ConeWalk

/-!
# Growth of both denominators and convergence of the rational slopes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

theorem fixed_separation (px : 0 < x) (u : Irrational x) (k : ℕ) (kp : 0 < k) :
    ∃ e : ℝ, 0 < e ∧ ∀ A : Beam, A.q = k → e ≤ A.magnitude x := by
  let y := (k:ℝ)*x
  let m := ⌊y⌋₊
  have a : (m:ℝ) < y := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) px.le)).lt_of_ne
    ((u.natCast_mul kp.ne').ne_nat m).symm
  have b : y < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨min (y-m) (m+1-y),lt_min (sub_pos.mpr a) (sub_pos.mpr b),fun A e => ?_⟩
  rw [Beam.magnitude,Beam.err,e]
  rcases le_or_gt A.p m with h|h
  · exact (min_le_left _ _).trans ((sub_le_sub_left
      (Nat.cast_le.mpr h : (A.p:ℝ) ≤ m) y).trans (le_abs_self _))
  have g : (m:ℝ)+1 ≤ A.p := by exact_mod_cast h
  apply (min_le_right _ _).trans
  rw [abs_sub_comm]
  exact (sub_le_sub_right g y).trans (le_abs_self _)

theorem grow_beam {U V : ℕ → Beam}
    (px : 0 < x) (u : Irrational x) (w : ∀ n, Frame x σ (U n) (V n))
    (g : Tendsto (fun n => (U n).q + (V n).q) atTop atTop) :
    Tendsto (fun n => ((U n).q:ℝ)) atTop atTop := by
  have h (k : ℕ) : ∀ᶠ n in atTop, (U n).q ≠ k := by
    by_cases e : k = 0
    · exact Eventually.of_forall fun n => e.symm ▸ (U n).pos.ne'
    obtain ⟨d,p,r⟩ := fixed_separation px u k (Nat.pos_of_ne_zero e)
    have t := (tendsto_natCast_atTop_atTop (R := ℝ)).comp g
    filter_upwards [t.eventually (eventually_gt_atTop (k+1/d))] with n z
    intro v
    change (k:ℝ)+1/d < ↑((U n).q+(V n).q) at z
    rw [v,Nat.cast_add,add_lt_add_iff_left,div_lt_iff₀ p] at z
    exact ((w n).bound.not_ge (z.le.trans (mul_le_mul_of_nonneg_left (r _ v)
      (V n).positive.le)))
  refine tendsto_natCast_atTop_atTop.comp (f := fun n => (U n).q) (tendsto_atTop.mpr ?_)
  intro k
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr (fun i _ => h i)] with n l
  exact le_of_not_gt fun e => l _ (Finset.mem_range.mpr e) rfl

theorem Pairing.grows (px : 0 < x) (u : Irrational x) :
    Tendsto (fun n => ((walk px u n).lo.q:ℝ)) atTop atTop ∧
    Tendsto (fun n => ((walk px u n).hi.q:ℝ)) atTop atTop := by
  exact ⟨grow_beam px u (fun n => (walk px u n).frame) (grow px u),
    grow_beam px u (fun n => (walk px u n).frame.flip)
      ((grow px u).congr fun n => Nat.add_comm _ _)⟩

theorem Beam.slope_dist (A : Beam) (x : ℝ) : |A.slope-x| = A.magnitude x / A.q := by
  rw [Beam.slope,div_sub' A.positive.ne',abs_div,abs_of_pos A.positive,
    Beam.magnitude,Beam.err,abs_sub_comm]

theorem slope_limit {U : ℕ → Beam} (w : ∀ n, (U n).magnitude x < 1)
    (g : Tendsto (fun n => ((U n).q:ℝ)) atTop atTop) :
    Tendsto (fun n => (U n).slope) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq,Beam.slope_dist]
  exact squeeze_zero (fun n => div_nonneg (abs_nonneg _) (U n).positive.le)
    (fun n => div_le_div_of_nonneg_right (w n).le (U n).positive.le)
    (tendsto_const_nhds.div_atTop g)

end Cone
end FeedbackProof
end
