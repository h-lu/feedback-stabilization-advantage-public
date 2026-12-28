module

public import FeedbackRates.Proofs.Presentation

/-!
# Archimedean and denominator estimates for a central interpolation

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

namespace Window
variable {X : Type}

open Matrix Estimate
variable [Fintype X] [DecidableEq X] {C B Y : ℝ}

variable {F : Coordinates X}

def orthogonal (F : Coordinates X) : Prop := ∀ g, ∃ y, balanced (conjugate F.rows g) y

theorem present_cost (e : orthogonal F) {a : X → A} (h : denominator (F.operator a) B)
    (w : X → ℝ) (p : ∀ i, 0 ≤ w i) (b : ∀ g i, ‖included g (a i)‖ ≤ exp (w i))
    (l : ∑ i, (log 2 + w i) ≤ Fintype.card X * B) :
    affordable (present (F.operator a)) B := by
  refine ⟨present_denom h,fun c g => ?_⟩
  obtain ⟨y,u⟩ := e g
  rw [value,at_det,show atPlace ((present (F.operator a)).submatrix id c) g =
    (conjugate (present (F.operator a)) g).submatrix id c from rfl,present_galois]
  exact (combined_bound (F.left_basis g a) u w p (b g) c).trans (Real.exp_le_exp.mpr l)

structure Control (q : ℚ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  diff : ∀ g, ‖included g ((q:A)-1)‖ ≤ exp C
  inv : ∀ g, ‖included g (q:A)⁻¹‖ ≤ exp C
  direct : ∀ g, ‖included g (q:A)‖ ≤ exp C

omit [Fintype X] [DecidableEq X] in
theorem control_exists (q : ℚ) : ∃ C, Control q C := by
  let C := ‖(q:ℂ)-1‖ + ‖(q:ℂ)⁻¹‖ + ‖(q:ℂ)‖
  have p : 0 ≤ C := by positivity
  have l := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C)
  refine ⟨C,p,fun g => ?_, fun g => ?_, fun g => ?_⟩ <;>
    simp only [map_sub,map_ratCast,map_one,map_inv₀] <;>
    apply le_trans _ l <;> unfold C <;>
    linarith [norm_nonneg ((q:ℂ)-1),norm_nonneg ((q:ℂ)⁻¹),norm_nonneg (q:ℂ)]

theorem total_cost {q : ℚ} {r : A} (eq : r^n = q) (cc : Control q C)
    (e : orthogonal F) (u : IsPrimitiveRoot z n) (p : 0 < n) (d : ι → X → ℕ)
    (h : ∀ i, knows F.frame z (d i)) (l : ∀ i x, d i x < n) (I : Finset ι)
    (T : ℤ) (D : ℕ) (h₀ : (multiplier n q D:ℝ) ≤ exp B)
    (h₁ : ∑ x, ((level n T (∑ i ∈ I, d i x)).natAbs:ℝ) ≤ Fintype.card X * Y)
    (h₂ : log 2+C+D*(5+3*C)+Y ≤ B) :
    affordable (present (F.operator (fun x => band n T D r (∑ i ∈ I, d i x)))) B := by
  let w := fun x => C + (level n T (∑ i ∈ I, d i x)).natAbs + D*(5+3*C)
  apply present_cost e ⟨_,multiplier_pos p q D,h₀,F.spectral_band eq u p d h l I T D⟩ w
  · have := cc.pos
    intro i
    dsimp [w]
    positivity
  · intro g i
    apply band_growth g cc.pos _ _ _ p <;> rw [eq]
    · exact cc.diff _
    · exact cc.inv _
    exact cc.direct _
  have v := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Fintype.card X))
  dsimp only [w]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith

end Window

end Kummer
end FeedbackProof
end
