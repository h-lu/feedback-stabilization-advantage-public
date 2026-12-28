module

public import FeedbackRates.Proofs.ClockEstimate

/-!
# A rank gap at a moving label in every coset of a prescribed finite-index subgroup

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

theorem read_self (q : Shape ι) (e : q.quad t = 0) (c : Fin n) (h : ι → Fin n) :
    diagonal (fun j => q.quad (fun i => offset c h h t i j)) = 0 := by
  have k : q.quad (normalized t) = 0 := by rw [q.normalized_quad,e,Complex.ofReal_zero,zero_div]
  have v (i : ι) (j : Fin n) : offset c h h t i j = normalized t i := by
    rw [offset,translated,add_sub_cancel_left]
    rfl
  simp only [v,k,Matrix.diagonal_zero]

def spread (H : Subgroup G) (M : Matrix (Fin n) (Fin n) A) (g : G) (m : ℕ) (σ : ℝ) :=
  small (conjugate M g) (allowance n m) (exp (-(σ*n))) ∧
  n ≤ M.rank + allowance n m ∧
  ∃ g' : G, (g' : G ⧸ H) = (g : G ⧸ H) ∧
    ∀ k : ℕ, small (conjugate M g') k (exp (-(σ*n))) → n ≤ k + allowance n m

theorem rank_gap (q : Shape ι) [DecidableEq ι] [Fintype ι]
    (v : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t)
    (e : q.quad t = 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ H : Subgroup G, ∀ [H.FiniteIndex],
      ∀ᶠ n : ℕ in atTop, ∀ {z : A}, (z:ℂ) = primitive n →
        ∀ {r : ι → A}, marked n t r → ∀ {g c h}, Labels n z r g c h →
        spread H (probe q n z r c h) g m σ := by
  obtain ⟨σ,p,w⟩ := estimate q (fun i => u.ne_zero i) m
  refine ⟨σ,p,fun H _ => ?_⟩
  obtain ⟨D,d,b⟩ := stable v u H
  have a : 0 < ‖normalized t q.b‖ :=
    norm_pos_iff.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr (u.ne_zero _)) theta_ne)
  filter_upwards [w,eventually_gt_atTop D,(decay p 2 1).eventually_lt_const a] with n l i x
  intro z y r f g c h j
  obtain ⟨g',h',k,j',v'⟩ := change_label q d i
    (b (d.trans i) f (fun i => if i = q.a then 1 else 0)) y j f
  have r₀ := l y f j h
  rw [read_self q e,sub_zero] at r₀
  have r₁ := l y f j' h
  have gap (s : Fin n) :
      (n:ℝ)*(exp (-(σ*n)) + exp (-(σ*n))) <
        ‖q.quad (fun i => offset c h h' t i s)‖ := by
    apply lt_of_lt_of_le _ (offset_gap q e v' c s)
    rw [pow_one] at x
    linarith
  have a₁ := rank_lower (Real.exp_pos _).le r₁
    (fun s => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Nat.cast_nonneg _)) (gap s))
  rw [conjugate_rank] at a₁
  exact ⟨r₀,a₁,g',k,fun _ b => split_lower (Real.exp_pos _).le (Real.exp_pos _).le r₁ b gap⟩

end Clock

end Kummer
end FeedbackProof
end
