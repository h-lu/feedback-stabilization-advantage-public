module

public import FeedbackRates.Proofs.WeylCorrection

/-!
# An estimate simultaneously for every nearby choice of branch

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

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

variable {H J : ι → ℕ} {M : Matrix (Fin n) (Fin n) ℂ}

def position (t : ι → ℝ) (H J : ι → ℕ) (i : ι) :=
  liftLog (t i) (H i) - theta*J i

def value (q : Shape ι) (n : ℕ) (t : ι → ℝ) (H J : ι → ℕ) :=
  let u := position t H J
  center n (u q.a) (u q.b) - center n (u q.c) (u q.d)

theorem scaling (b : small (M - scalarMatrix n v) k B) (u : ℂ) :
    small (u • M - scalarMatrix n (u*v)) k (‖u‖ * B) := by
  obtain ⟨X,r,h⟩ := b
  refine ⟨u • X,(scale_le _ _).trans r,fun i j => ?_⟩
  have e : scalarMatrix n (u*v) = u • scalarMatrix n v := by
    rw [scalarMatrix,scalarMatrix,← Matrix.diagonal_smul]
    rfl
  rw [e,← smul_sub,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)

theorem individual (p : 0 < n) (d : rangeEstimate n m δ σ)
    (l : included g z = primitive n) (a : ∀ i, included g (r i) = mark n (liftLog (t i) (H i)))
    (y : ∀ i, ‖liftLog (t i) (H i)‖ ≤ δ*n) (b : ∀ i, J i ≤ n) (i j : ι) :
    small (conjugate (probe n z (r i) (r j) (J i) (J j)) g -
      scalarMatrix n (center n (position t H J i) (position t H J j)))
      (allowance n m) (exp (|t i|+|t j|) * exp (-(σ*n))) := by
  have h := scaling (d l (a i) (a j) (y _) (y _))
    (included g (correction z (r i) (r j) (J i) (J j)))
  rw [corrected p l (a i) (a j)] at h
  have e : conjugate (probe n z (r i) (r j) (J i) (J j)) g =
      included g (correction z (r i) (r j) (J i) (J j)) • observedAt n z (r i) (r j) g := by
    ext u v
    simp only [conjugate,probe,observedAt,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  rw [e]
  exact h.mono le_rfl (mul_le_mul_of_nonneg_right
    (correction_cost p l (a i) (a j) (J i) (J j) (b _) (b _)) (Real.exp_pos _).le)

def short (δ : ℝ) (n : ℕ) (H : ι → ℕ) := ∀ i, (H i:ℝ) ≤ δ*n

theorem small_lift [Fintype ι] (a : 0 < δ) (t : ι → ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ι → ℕ, short γ n H →
      ∀ i, ‖liftLog (t i) (H i)‖ ≤ δ*n := by
  have y := norm_pos_iff.mpr theta_ne
  let γ := min 1 (δ/2/‖theta‖)
  have h : γ*‖theta‖ ≤ δ/2 := (le_div_iff₀ y).mp (min_le_right _ _)
  have r := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (half_pos a)
  have e := eventually_all.mpr (fun i => r.eventually (eventually_ge_atTop |t i|))
  refine ⟨γ,lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  filter_upwards [e] with n f
  intro H b i
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_natCast]
  have w : |t i| ≤ δ/2*n := f i
  linarith only [w,mul_le_mul_of_nonneg_left (b i) y.le,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

end Weyl

end Clock

end Kummer
end FeedbackProof
end
