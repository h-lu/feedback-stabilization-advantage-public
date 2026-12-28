module

public import FeedbackRates.Proofs.Transform

/-!
# Comparing logarithmic rates at two cost vectors

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Real (exp log)
variable {A : Family m d} {c b : Vec m} {s t C : ℝ}

theorem cost_difference [NeZero m] [NeZero d]
    (h : ∀ i, c i - b i ≤ C) :
    F (scale A c) ≤ exp C * F (scale A b) ∧ L (scale A c) ≤ exp C * L (scale A b) := by
  apply factor_bound (Real.exp_pos _)
  intro i
  refine ⟨exp (c i - b i),by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (h i),?_⟩
  rw [scale,scale,smul_smul,← Real.exp_add,sub_add_cancel]

theorem distance_factor {x y : ℝ} (px : 0 < x) (py : 0 < y)
    (u : x ≤ exp C*y) (v : y ≤ exp C*x) : |log x - log y| ≤ C := by
  have h := Real.log_le_log px u
  have g := Real.log_le_log py v
  rw [Real.log_mul (Real.exp_pos _).ne' py.ne',Real.log_exp] at h
  rw [Real.log_mul (Real.exp_pos _).ne' px.ne',Real.log_exp] at g
  rw [abs_le]
  constructor <;> linarith

theorem cost_max [NeZero m] (c : Vec m) (i : Fin m) : |c i| ≤ sSup (Set.range fun j => |c j|) :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self _)

theorem ray_difference [NeZero m] [NeZero d] (A : Family m d) (c : Vec m) (s t : ℝ)
    (b : ∀ i, |c i| ≤ C) :
    F (scale A (fun i => s*c i)) ≤ exp (C*|s-t|)*F (scale A (fun i => t*c i)) ∧
    L (scale A (fun i => s*c i)) ≤ exp (C*|s-t|)*L (scale A (fun i => t*c i)) := by
  apply cost_difference
  intro i
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (b i) (abs_nonneg _)

theorem scaled_continuous [NeZero m] [NeZero d] (A : Family m d) (c : Vec m) :
    Continuous (fun t : ℝ => F (scale A (fun i => t*c i))) := by
  let C := sSup (Set.range fun i => |c i|)
  rw [continuous_iff_continuousAt]
  intro s
  let f := fun t : ℝ => F (scale A (fun i => t*c i))
  have cont : Continuous (fun t => exp (C*|t-s|)) := by fun_prop
  have v : Tendsto (fun t => exp (C*|t-s|)) (𝓝 s) (𝓝 1) := by
    simpa using (cont.tendsto s)
  have hi : Tendsto (fun t => exp (C*|t-s|)*f s) (𝓝 s) (𝓝 (f s)) := by
    simpa using v.mul_const (f s)
  have lo : Tendsto (fun t => f s/exp (C*|t-s|)) (𝓝 s) (𝓝 (f s)) := by
    simpa using! (tendsto_const_nhds (x := f s)).div v one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi _ (fun t => (ray_difference A c t s (cost_max c)).1)
  intro t
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm,abs_sub_comm]
  exact (ray_difference A c s t (cost_max c)).1

end FeedbackProof
end
