module

public import FeedbackRates.Proofs.BandWidth

/-!
# Linear logarithmic heights and an arbitrarily small fraction of the total degree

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

theorem thin (R : ℝ) : ∀ᶠ d : ℕ in atTop, R*Window.width d ≤ (d:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (16*R^2))] with d u v
  have y : 1 ≤ (d:ℝ) := by exact_mod_cast u
  have w : (Window.width d:ℝ)^2 ≤ 16*d := by linarith only [Window.width_upper d,y]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg R),
    mul_le_mul_of_nonneg_right v (Nat.cast_nonneg d)]

def terms (δ : ℝ) (d : ℕ) := ⌈δ*d⌉₊

theorem within (e : 0 < δ) : ∀ᶠ d : ℕ in atTop, (terms δ d:ℝ) ≤ 2*δ*d := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop e).eventually
    (eventually_ge_atTop 1)] with d h
  unfold terms
  linarith only [h,Nat.ceil_lt_add_one (show (0:ℝ) ≤ δ*d by positivity)]

def suitable (H : Subgroup G) (M P m d : ℕ) (B C δ : ℝ) :=
  ∃ K σ : ℝ, 0 ≤ K ∧ 0 ≤ σ ∧
    K + exp σ * (↑(m*Window.width d*P)*C) ≤ σ*terms δ d ∧
    H.index * (M * (4*(B*d)+2*(↑(m*Window.width d*P)*C)+1)) + log 2 < 1/(m:ℝ)*K

theorem eventually_suitable (H : Subgroup G) (M P m : ℕ) (u : 0 < m)
    (b : 0 ≤ B) (c : 0 ≤ C) (e : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, suitable H M P m d B C δ := by
  let F := estimate H M P m B C
  let σ := ((m:ℝ)*F+1)/δ
  have v : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have f : 0 ≤ F := by unfold F estimate; positivity
  have j : 0 ≤ σ := by unfold σ; positivity
  filter_upwards [eventually_ge_atTop 1,thin 1,thin (exp σ*(m*P*C))] with d l s y
  have a : 1 ≤ (d:ℝ) := by exact_mod_cast l
  refine ⟨(m:ℝ)*(F*d),σ,by positivity,j,?_,?_⟩
  · have w : δ*d ≤ (terms δ d:ℝ) := Nat.le_ceil _
    have t := mul_le_mul_of_nonneg_left w j
    rw [← mul_assoc,show σ * δ = (m:ℝ)*F+1 from div_mul_cancel₀ _ e.ne'] at t
    push_cast
    linarith only [t,y]
  rw [← mul_assoc (1/(m:ℝ)),div_mul_cancel₀ _ (by positivity),one_mul]
  have h := mul_le_mul_of_nonneg_left s
    (show (0:ℝ) ≤ H.index * (M * (2*(m*P*C))) by positivity)
  have w := mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ H.index * (M:ℝ) + log 2 by positivity)
  unfold F estimate
  push_cast
  linarith only [w,h,a]

end Band

end Kummer
end FeedbackProof
end
