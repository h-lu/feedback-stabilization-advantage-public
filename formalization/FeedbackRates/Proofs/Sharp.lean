module

public import FeedbackRates.Proofs.IntegerLift

/-!
# Sharpness of the gap coefficient with an integral endpoint

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

theorem rational_of_integral {A : Family m d} (h : integral A) : rational A := by
  intro i j l
  obtain ⟨z,hz⟩ := h i j l
  exact ⟨z,by simpa using hz⟩

theorem injective_smul {A : Family m d} (h : Function.Injective A) {r : ℝ} (p : r ≠ 0) :
    Function.Injective (r • A) := by
  intro i j e
  apply h
  rw [← inv_smul_smul₀ p (A i),← inv_smul_smul₀ p (A j)]
  exact congrArg (fun M : Mat d => r⁻¹ • M) e

open Lift

theorem prove_raySharp :
  ∀ m : ℕ, 2 ≤ m → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ (B : Family m 2) (c : Fin m → ℝ), unimod B ∧ Function.Injective B ∧
      Function.Injective (ray B c t) ∧ rational (ray B c t) ∧ integral (ray B c t) ∧
      0 < gap B c t ∧ gap B c (u * t) < ((1 + u) / 2 + ε) * gap B c t := by
  intro m hm u hu t pt ε pe
  let := large_ne hm
  have lm := Real.log_pos (by exact_mod_cast (show 1 < m from hm) : 1 < (m:ℝ))
  let g (u : ℝ) (K : ℕ) := gap (lifts m K (1/2)) (prices m K t) (u*t)
  have l (v) (h : v ∈ Icc (0:ℝ) 1) : Tendsto (g v) (large m) (𝓝 ((1+v)/2 * Real.log m)) := by
    apply (along.mp ((prove_affineLimits m hm).2.2 v h)).congr'
    filter_upwards [large_ok] with K hk
    exact (ray_gap hm hk pt v).symm
  have l₁ : Tendsto (g 1) (large m) (𝓝 (Real.log m)) := by
    simpa using l 1 ⟨zero_le_one,le_rfl⟩
  have b := (l u hu).eventually_lt (l₁.const_mul ((1+u)/2+ε))
    (by linarith [mul_pos pe lm])
  obtain ⟨K,hk,gt,lt⟩ := (large_ok.and ((l₁.eventually_const_lt lm).and b)).exists
  have h := slope_ne hm hk
  have e := ray_end hm hk pt
  have r : integral (ray (lifts m K (1/2)) (prices m K t) t) := by rw [e]; exact integer_point hm hk
  refine ⟨lifts m K (1/2),prices m K t,Lift.normal h,injective h _,?_,rational_of_integral r,r,?_,?_⟩
  · rw [e]
    exact injective_smul (injective h _) (factor_pos hm hk).ne'
  · simpa only [g,one_mul] using gt
  simpa only [g,one_mul] using lt

end FeedbackProof
end
