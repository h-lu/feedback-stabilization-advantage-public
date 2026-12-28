module

public import FeedbackRates.Proofs.ConeMajorant

/-!
# Estimates for both the whole strip and the rectangular truncation error

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

variable (h : seriesData a b r s) (f : Frame (nu a b) σ A B)
  (p : 0 < c) (u : A.Decays a b r s (2*c)) (v : B.Decays a b r s (2*c))
include h f p u v

theorem omitted (T : Finset Point)
    (m : ∀ i, insideCone (A.tilt B (nu a b)) i → i ∉ T → y ≤ (A.mix B i).1) :
    |W a b r s σ A B - ∑ i ∈ T, layer a b r s σ A B i| ≤ exp (-(y*c))*factor c := by
  have t := layer_sum h f p u v
  have g := (grid_sum p).mul_left (exp (-(y*c)))
  rw [W,← t.sum_add_tsum_compl (s := T),add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun _ => layer_nn h f _),factor,← (grid_sum p).tsum_mul_left]
  apply Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective _
    _ (t.subtype _) g
  · exact fun i _ => mul_nonneg (Real.exp_pos _).le (grid_pos _ _).le
  intro i
  change layer a b r s σ A B i ≤ exp (-(y*c))*grid c i
  by_cases e : insideCone (A.tilt B (nu a b)) i
  · exact (layer_bound h f u v i).trans (grid_bound p (m i e i.property))
  rw [layer_zero f e]
  exact mul_nonneg (Real.exp_pos _).le (grid_pos _ _).le

theorem upper_W (m : ∀ i, insideCone (A.tilt B (nu a b)) i → y ≤ (A.mix B i).1) :
    W a b r s σ A B ≤ exp (-(y*c))*factor c := by
  have l := omitted h f p u v ∅ (fun i e _ => m i e)
  rw [Finset.sum_empty,sub_zero] at l
  exact (le_abs_self _).trans l

omit h f p u v in
theorem mix_q (A B : Beam) (i : Point) :
    (A.q:ℝ)*i.1 ≤ (A.mix B i).1 ∧ (B.q:ℝ)*i.2 ≤ (A.mix B i).1 := by
  simp only [Beam.mix,Nat.cast_add,Nat.cast_mul]
  constructor <;> simp <;> positivity

theorem W_small : W a b r s σ A B ≤ exp (-(B.q*c))*factor c := by
  apply upper_W h f p u v
  intro i w
  exact (le_mul_of_one_le_right B.positive.le (Nat.one_le_cast.mpr w.1)).trans (mix_q A B i).2

theorem W_steep : W a b r s σ A B ≤ exp (-(A.q/(A.tilt B (nu a b))*c))*factor c := by
  apply upper_W h f p u v
  intro i w
  have t := div_lt_iff₀ f.tilt_pos |>.mpr ((Nat.one_le_cast.mpr w.1).trans_lt w.2)
  rw [div_eq_mul_one_div (A.q:ℝ)]
  exact (mul_le_mul_of_nonneg_left t.le A.positive.le).trans (mix_q A B i).1

theorem remainder_bound (N : ℕ) (l : y ≤ A.q) (r' : y ≤ B.q) :
    |W a b r s σ A B - ∑ i ∈ points (A.tilt B (nu a b)) N, layer a b r s σ A B i| ≤
      exp (-(y*N*c))*factor c := by
  apply omitted h f p u v
  intro i w t
  have g : ¬ i ≤ (N,N) := fun e => t (mem_points.mpr ⟨e,w⟩)
  rcases le_or_gt i.1 N with e|e
  · have m : N < i.2 := lt_of_not_ge (fun a => g ⟨e,a⟩)
    exact (mul_le_mul r' (Nat.cast_le.mpr m.le) (Nat.cast_nonneg _) B.positive.le).trans
      (mix_q A B i).2
  exact (mul_le_mul l (Nat.cast_le.mpr e.le) (Nat.cast_nonneg _) A.positive.le).trans
    (mix_q A B i).1

end Cone
end FeedbackProof
end
