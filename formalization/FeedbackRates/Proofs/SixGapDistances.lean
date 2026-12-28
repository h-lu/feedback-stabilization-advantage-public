module

public import FeedbackRates.Proofs.SixGapAction

/-!
# Lower bounds from rational exponentials on two finite sets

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

/-- The exponential is Lipschitz on the half-line ending at the larger
logarithm. This estimate also works when one of the logarithms is negative. -/
theorem diff_upper (l : x ≤ H) :
    exp x - exp y ≤ exp H * |x-y| := by
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, show x+(y-x) = y by ring] at a
  calc
    _ ≤ exp x * (x-y) := by linarith
    _ ≤ exp x * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr l) (abs_nonneg _)

theorem absolute (l : x ≤ H) (r : y ≤ H) :
    |exp x - exp y| ≤ exp H * |x-y| := by
  apply abs_sub_le_iff.mpr
  exact ⟨diff_upper l,by rw [abs_sub_comm x]; exact diff_upper r⟩

theorem separated {δ : ℝ} (pos : 0 < δ) (size : δ ≤ exp H)
    (a : x ≤ H) (b : y ≤ H) (u : Zval (δ * exp x)) (v : Zval (δ * exp y))
    (ne : x ≠ y) : exp (-(2*H)) ≤ |x-y| := by
  have w : Zval (δ * (exp x - exp y)) := by
    rw [mul_sub,sub_eq_add_neg]
    exact u.add v.neg
  have k := integral_lower (sub_ne_zero.mpr (Real.exp_injective.ne ne)) pos w
  have m := k.trans (mul_le_mul size (absolute a b) (abs_nonneg _) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,← two_mul] at m
  rw [Real.exp_neg, inv_eq_one_div,div_le_iff₀' (Real.exp_pos _)]
  exact m

theorem spread {δ : ℝ} (pos : 0 < δ) (size : δ ≤ exp H) (hx : x ≠ 0) (u : Irrational α)
    (l : |x| ≤ exp H)
    (len : ∀ c : Power, (∀ i, c i ≤ D) → slope α c * x ≤ H)
    (int : ∀ c : Power, (∀ i, c i ≤ D) → Zval (δ * exp (slope α c * x)))
    (ha : ∀ i, a i ≤ D) (hb : ∀ i, b i ≤ D) (k : a ≠ b) :
    exp (-(3*H)) ≤ |slope α a - slope α b| := by
  have r := separated pos size (len _ ha) (len _ hb) (int _ ha) (int _ hb)
    (fun h => k (distinct_slope u (mul_right_cancel₀ hx h)))
  rw [← sub_mul,abs_mul] at r
  apply le_of_mul_le_mul_right _ (Real.exp_pos H)
  rw [← Real.exp_add,show -(3*H)+H = -(2*H) by ring]
  exact r.trans (mul_le_mul_of_nonneg_left l (abs_nonneg _))

end Torus.SixGap
end FeedbackProof
end
