module

public import FeedbackRates.Proofs.SlotCompleteness
public import FeedbackRates.Proofs.Coupling

/-!
# Clearing denominators with the two strict upper positions held free

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Claus
variable {B : Family m d} {s t : ℝ}

theorem den_mul {D : ℕ} (q : ℚ) (e : q.den ∣ D) : Zval (D * (q:ℝ)) := by
  obtain ⟨j,rfl⟩ := e
  refine ⟨(j:ℤ)*q.num,?_⟩
  have p : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def]
  push_cast
  field_simp

theorem clear_entries (h : rational B) :
    ∃ D : ℕ, 1 < D ∧ integral ((D:ℝ) • B) := by
  choose r e using h
  let g (j : Slot m d) := (r j.1 j.2.1 j.2.2).den
  let D := ∏ j, g j
  have p : 0 < D := Finset.prod_pos (fun _ _ => Rat.den_pos _)
  refine ⟨2*D,by omega,fun i a b => ?_⟩
  rw [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,e]
  exact den_mul _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem g
    (Finset.mem_univ (i,a,b))) _)

theorem positive_scale (g : positiveTri B) (h : 0 < s) : positiveTri (s • B) := by
  refine ⟨fun i j l e => ?_,fun i => ?_,fun i j => ?_⟩
  · simp [g.1 i j l e]
  · rw [Pi.smul_apply,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ h.ne') (g.2.1 i)
  rw [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  exact mul_pos h (g.2.2 _ _)

theorem inject_scale (g : Function.Injective B) (h : 0 < s) : Function.Injective (s • B) := by
  intro i j e
  apply g
  simpa only [Pi.smul_apply,inv_smul_smul₀ h.ne'] using congrArg (fun M : Mat d => s⁻¹ • M) e

theorem fill_scale (B : Family m d) (u v : Slot m d) (t x y : ℝ) :
    fill (t • B) u v (t*x) (t*y) = t • fill B u v x y := by
  ext i j r
  simp [fill,put,mul_ite]

theorem fill_scaled (B : Family m d) (u v : Slot m d) (h : 0 < t) (x y : ℝ) :
    fill (t • B) u v x y = t • fill B u v (x/t) (y/t) := by
  rw [← fill_scale,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']

end Claus
end FeedbackProof
end
