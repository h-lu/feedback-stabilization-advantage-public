module

public import FeedbackRates.Proofs.LiftLimits
public import FeedbackRates.Proofs.Reweight
public import FeedbackRates.Proofs.Policy

/-!
# Varying the lift exponent and slopes separately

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

theorem injective (h : ∀ i, f i ≠ 0) (p : ℝ) : Function.Injective (lift f p) := by
  intro i j e
  have e₁ := congrArg (fun A : Mat 2 => A 1 1) e
  have e₀ := congrArg (fun A : Mat 2 => A 0 1) e
  simp [lift] at e₁ e₀
  rw [e₁] at e₀
  apply Fin.ext
  exact_mod_cast mul_left_cancel₀ (Real.rpow_pos_of_pos (abs_pos.mpr (h j)) _).ne' e₀

theorem compare (h : ∀ i, f i ≠ 0) (s t : ℝ) (i : Fin m) :
    lift f s i = |f i|^(s-t) • lift f t i := by
  unfold lift
  rw [smul_smul,← Real.rpow_add (abs_pos.mpr (h i)),sub_add_sub_cancel]

theorem cost_form (h : ∀ i, f i ≠ 0) (s : ℝ) :
    lift f s = scale (lift f 0) (fun i => s*Real.log |f i|) := by
  ext1 i
  rw [compare h s 0,sub_zero,Real.rpow_def_of_pos (abs_pos.mpr (h i)),mul_comm]
  rfl

theorem continuous_F [NeZero m] (h : ∀ i, f i ≠ 0) :
    Continuous (fun p => F (lift f p)) := by
  convert scaled_continuous (lift f 0) (fun i => Real.log |f i|) using 1
  funext p
  exact congrArg F (cost_form h p)

theorem lift_at (h : ∀ i, f i ≠ 0) (p : ℝ) : ContinuousAt (fun g => lift g p) f := by
  apply continuousAt_pi.mpr
  intro i
  have c : ContinuousAt (fun g : Vec m => |g i|^(p-1)) f :=
    (continuous_apply i).continuousAt.abs.rpow_const (Or.inl (abs_ne_zero.mpr (h i)))
  apply c.smul
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro k
  fin_cases j <;> fin_cases k <;> simp <;> first | exact (continuous_apply i).continuousAt | exact continuousAt_const

theorem stable [NeZero m] (h : Crosses f) (b : F (lift f p) < r) :
    ∀ᶠ g in 𝓝 f, Crosses g ∧ F (lift g p) < r := by
  obtain ⟨h,⟨i,u⟩,j,v⟩ := h
  have nz : ∀ᶠ g in 𝓝 f, ∀ i, g i ≠ 0 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_ne (h i)
  have top := (lift_at h p).eventually (F_upper _ _ b)
  filter_upwards [nz,top,((continuous_apply i).continuousAt.abs.eventually_lt_const u),
    ((continuous_apply j).continuousAt.abs.eventually_const_lt v)] with g ng fg l d
  exact ⟨⟨ng,⟨i,l⟩,⟨j,d⟩⟩,fg⟩

theorem lifts_small (hm : 2 ≤ m) (hr : 1/(m:ℝ) < r) :
    ∃ K, admissibleK m K ∧ F (lifts m K (tilt m K)) < r := by
  let := large_ne hm
  obtain ⟨K,hk,b⟩ := (large_ok.and ((along.mp (prove_affineLimits m hm).1).eventually_lt_const hr)).exists
  exact ⟨K,hk,b⟩

theorem real_path (hm : 2 ≤ m) (hr : 1/(m:ℝ) < r) (r₁ : r ≤ 1) :
    ∃ A : Family m 2, Function.Injective A ∧ regular A ∧ upper A ∧ L A = 1 ∧ F A = r := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨K,hk,b⟩ := lifts_small hm hr
  let f := slope m K
  have c : Crosses f := crosses hm hk
  obtain ⟨l,u⟩ := tilt_bounds hm hk
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc' l.le (continuous_F c.1).continuousOn
    (show r ∈ Icc (F (lift f (tilt m K))) (F (lift f 0)) from ⟨b.le,r₁.trans_eq (at_zero c).symm⟩)
  exact ⟨_,injective c.1 p,reg c.1 p,tr _ _,common c ⟨hp.1,by linarith [hp.2]⟩,e⟩

end Lift
end FeedbackProof
end
