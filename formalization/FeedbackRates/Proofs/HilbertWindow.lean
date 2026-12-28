module

public import FeedbackRates.Proofs.HilbertObservation

/-!
# A common window for all conjugates and almost coincident labels

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


def band (n : ℕ) (δ : ℝ) (s : ι → ℤ) : Prop := ∀ i, |(s i:ℝ)| ≤ δ * n

def scale (σ : ℝ) := 1 / (1 + 4 * exp σ * ‖theta‖)

theorem scale_bounds (σ : ℝ) : 0 < scale σ ∧ scale σ ≤ 1 := by
  unfold scale
  refine ⟨by positivity, div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))⟩

theorem step_line (σ : ℝ) (a : exp σ * (4*|x|) ≤ n)
    {s : ℤ} (b : |(s:ℝ)| ≤ scale σ * n) :
    exp σ * (2*‖line x s‖) ≤ n := by
  have g := norm_add_le (x:ℂ) (theta * s)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_intCast] at g
  have t := mul_le_mul_of_nonneg_left b
    (show 0 ≤ 4 * exp σ * ‖theta‖ by positivity)
  have d : 4 * exp σ * ‖theta‖ * scale σ ≤ 1 := by
    rw [scale,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have l := mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) n)
  unfold line
  linarith only [a,t,l,mul_le_mul_of_nonneg_left g (Real.exp_pos σ).le]

theorem simple_bounds (e : 0 ≤ σ) (a : exp σ * (4*|x|) ≤ n) {s : ℤ}
    (b : |(s:ℝ)| ≤ scale σ * n) :
    exp σ * (2*|x|) ≤ n ∧ ‖line (2*x) s‖ ≤ n := by
  constructor
  · exact (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x] : 2*|x| ≤ 4*|x|)
      (Real.exp_pos _).le).trans a
  have h := step_line σ a b
  have g : ‖line (2*x) s‖ ≤ |x| + ‖line x s‖ := by
    rw [show line (2*x) s = (x:ℂ) + line x s by unfold line; push_cast; ring]
    simpa using norm_add_le (x:ℂ) (line x s)
  linarith only [a,h,g,abs_nonneg x,mul_le_mul_of_nonneg_right
    (Real.one_le_exp e) (abs_nonneg x),mul_le_mul_of_nonneg_right (Real.one_le_exp e)
      (norm_nonneg (line x s))]

theorem large [Fintype ι] (σ : ℝ) (t : ι → ℝ) :
    ∀ᶠ n : ℕ in atTop, (∀ i, exp |t i| ≤ n) ∧
      (∀ i, exp σ * (4*|t i|) ≤ n) := by
  have r : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  exact (eventually_all.mpr fun i => r.eventually (eventually_ge_atTop _)).and
    (eventually_all.mpr fun i => r.eventually (eventually_ge_atTop _))

theorem times (b : 0 < B) (m n : ℕ) :
    (B+2)*n ≤ ((B+2)/step m) * (⌈step m*n⌉₊:ℝ) := by
  have v := (step_bounds m).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil (step m*n)) (by positivity))
  exact le_of_eq (by field_simp)

end Hilbert
end Kummer
end FeedbackProof
end
