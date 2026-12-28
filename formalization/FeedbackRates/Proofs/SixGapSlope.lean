module

public import FeedbackRates.Proofs.SixGapCut

/-!
# Structure at a close but nonzero determinant

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

open LogMatrix.Patch.Contact.Divided
open Eff LogTest
variable {Q : Query} {f : Query → ℕ} {i j : Fin 4}
variable {i₀ i₁ i₂ i₃ : Fin 4} {w : ℝ}

theorem rational_direction (p : 1 ≤ N) (a : cost N y) (b : cost N v)
    (d : ∃ m n : ℕ, m ≤ N ∧ 0 < n ∧ n ≤ N ∧ (n:ℝ)*α = m)
    (e : |v-α*y| ≤ margin N N N) : v = α*y := by
  obtain ⟨m,n,f,g,h,k⟩ := d
  have r : N*N ≤ budget N N N := by
    unfold budget
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  have i := (b.times n).weaken ((Nat.mul_le_mul_right N h).trans r)
  have j := (a.times m).weaken ((Nat.mul_le_mul_right N f).trans r)
  have t : (n:ℝ)*v = m*y := by
    apply cost.gap (budget_pos p p p) i j
    rw [← k,mul_assoc,← mul_sub,abs_mul,Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.mpr h) e (abs_nonneg _) (Nat.cast_nonneg _)).trans
      (under_radius p)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr g.ne')
  rw [t,← mul_assoc,k]

/-- The measured slope is irrational and has no independent exact companion
whose two coordinates fit the indicated budget. -/
def solo (N : ℕ) (x u : ℝ) : Prop :=
  Irrational (u/x) ∧ ∀ z : ℝ, cost N z → cost N (u/x*z) → ∃ a : ℚ, z = a*x

theorem solo_of_miss (p : 1 ≤ N) (n : x ≠ 0)
    (a : cost N x) (b : cost N u) (c : cost N y) (d : cost N v)
    (rat : ¬Irrational (u/x) →
      ∃ m n : ℕ, m ≤ N ∧ 0 < n ∧ n ≤ N ∧ (n:ℝ)*(u/x) = m)
    (e : |v-u/x*y| ≤ margin N N N) (k : v ≠ u/x*y) : solo N x u := by
  have t : Irrational (u/x) := by_contra fun s =>
    k (rational_direction p c d (rat s) e)
  refine ⟨t,fun z f g => ?_⟩
  have h : ¬ Irrational (z/x) := fun r => k (isolated p p p n r t a
    (by rwa [div_mul_cancel₀ _ n]) f g c d e).1
  obtain ⟨w,i⟩ := not_not.mp h
  exact ⟨w,by rw [i,div_mul_cancel₀ _ n]⟩

def plane (N : ℕ) (x u y v : ℝ) : Prop :=
  ∀ z w : ℝ, cost N z → cost N w → |w-u/x*z| ≤ margin N N N →
    ∃ a b : ℚ, z = a*x + b*y ∧ w = a*u + b*v

theorem plane_of_miss (p : 1 ≤ N) (n : x ≠ 0)
    (a : cost N x) (b : cost N u) (c : cost N y) (d : cost N v)
    (t : Irrational (u/x)) (r : Irrational (y/x))
    (e : |v-u/x*y| ≤ margin N N N) : plane N x u y v := by
  intro z w f g i
  have j := agreement p p p n t a (by rwa [div_mul_cancel₀ _ n]) c d f g e i
  simpa only [div_mul_cancel₀ _ n] using j.reduce n r

theorem miss (h : queryData Q) (b : Refined.amount Q ≤ N)
    (d : Patch.table Q i₀ * Patch.table Q i₃ ≠ Patch.table Q i₂ * Patch.table Q i₁)
    (e : |Patch.table Q i₀ * Patch.table Q i₃ - Patch.table Q i₂ * Patch.table Q i₁| ≤
      exp (-(2*N))*margin N N N) : solo N (Patch.table Q i₀) (Patch.table Q i₁) := by
  have t : 1 ≤ N := le_trans (by decide) ((Refined.small_number Q).trans b)
  have n : Patch.table Q i₀ ≠ 0 := (Real.log_pos (base_lower h _)).ne'
  refine solo_of_miss t n (entry h b _) (entry h b _) (entry h b _) (entry h b _)
    (short_ratio h b) (tilt n (entry h b _) e) ?_
  intro r
  apply d
  rw [r]
  field_simp

end Torus.SixGap
end FeedbackProof
end
