module

public import FeedbackRates.Proofs.WeylGap

/-!
# Detection of the branch and of the underlying quadratic relation at the same time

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

variable {H J : ι → ℕ} {L : ℕ} {q : Shape ι}

theorem short.box (a : short δ n H) : box ⌊δ*n⌋₊ H :=
  fun i => Nat.le_floor (a i)

theorem short_gap [Fintype ι] (v : covers q) (u : LinearIndependent ℚ t)
    (p : ∀ i, rationalExp (t i)) (b : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ H J : ι → ℕ, short δ n H → short δ n J →
      H ≠ J → n * (exp (-(σ*n))+exp (-(σ*n))) < ‖value q n t H J‖ := by
  obtain ⟨C,h,e⟩ := scaled_gap v u p
  let δ := σ/2/C
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (decay (half_pos b) 2 2).eventually_lt_const zero_lt_one] with n a f
  intro H J l k z
  have m : C*↑⌊δ*n⌋₊ ≤ σ/2*n := by
    rw [show σ/2*(n:ℝ) = C*(δ*n) by unfold δ; field_simp]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) h.le
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ exp (C*↑⌊δ*n⌋₊)*n)
  refine lt_of_lt_of_le ?_ (e a l.box k.box z)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr m) (Nat.cast_nonneg n))
    (by positivity)) ?_
  rw [show -((σ/2)*n) = σ/2*n + -(σ*n) by ring,Real.exp_add] at f
  exact lt_of_eq_of_lt (by ring) f

def base (t : ι → ℝ) (i j : ι) : ℂ := (t i:ℂ)*t j/theta

theorem base_eq (t : ι → ℝ) (q : Shape ι) :
    base t q.a q.b = base t q.c q.d ↔ q.quad t = 0 := by
  rw [base,base,div_left_inj₀ theta_ne,Shape.quad,sub_eq_zero,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj]

theorem match_value (q : Shape ι) (n : ℕ) (t : ι → ℝ) (H : ι → ℕ) :
    value q n t H H = mark n (base t q.a q.b) - mark n (base t q.c q.d) := by
  simp only [value,center,position,liftLog,add_sub_cancel_right,mark,base,div_div]

theorem exact_value (e : q.quad t = 0) (n : ℕ) (H : ι → ℕ) :
    scalarMatrix n (value q n t H H) = 0 := by
  rw [match_value,(base_eq t q).mpr e,sub_self,scalarMatrix]
  exact Matrix.diagonal_zero

theorem scalar_gap [Fintype ι] (v : covers q) (u : LinearIndependent ℚ t)
    (p : ∀ i, rationalExp (t i)) (b : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ H J : ι → ℕ, short δ n H → short δ n J →
      ¬(q.quad t = 0 ∧ H = J) →
      n * (exp (-(σ*n))+exp (-(σ*n))) < ‖value q n t H J‖ := by
  obtain ⟨δ,k,r⟩ := short_gap v u p b
  refine ⟨δ,k,?_⟩
  by_cases a : q.quad t = 0
  · filter_upwards [r] with n y H J f l h
    exact y H J f l (fun j => h ⟨a,j⟩)
  have d : base t q.a q.b ≠ base t q.c q.d := mt (base_eq t q).mp a
  filter_upwards [r,discern b b d] with n y g H J f l _
  by_cases e : H = J
  · rw [e,match_value]
    exact g
  exact y H J f l e

end Weyl

end Clock

end Kummer
end FeedbackProof
end
