module

public import FeedbackRates.Proofs.SixGapScale

/-!
# A uniform count for distinct first coordinates with a common approximate slope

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


/-- Rational pairs on or sufficiently close to a fixed line occupy at most
quadratically many first coordinates. Denominators may vary with the sample. -/
theorem population [Fintype ι] (h : 1 ≤ N) (inj : Function.Injective s)
    (o : ∃ i, s i = 0 ∧ t i = 0)
    (u : ∃ i, s i ≠ 0 ∧ t i = α*s i) (irr : Irrational α)
    (b : ∀ i, cost N (s i)) (e : ∀ i, cost N (t i)) (k : ∀ i, |t i - α*s i| ≤ radius N) :
    Fintype.card ι ≤ 2^29*N^2 := by
  choose δ p l y z using fun j => cost.pair (b j) (e j) (widthFor N)
  have c (j) := side h (b j) (e j) (k j)
  have w : 0 ≤ (widthFor N:ℝ)*N := by positivity
  have a : 2*(widthFor N:ℝ)*N ≤ fuel N / 2 := by unfold fuel; linarith
  have f : Samples s t (widthFor N) δ α (fuel N) :=
    ⟨fuel_one h,width_pos h,many h,enough h,inj,o,u,irr,p,y,
      fun j => (l j).trans (Real.exp_le_exp.mpr a),
      fun j => (b j).1.trans (by linarith [fuel_large h,Nat.cast_nonneg (α:=ℝ) N]),
      fun i j => two_sides h (c i) (c j),
      fun i v g => (cost.read_le (b i) (e i) v g).trans (by linarith [fuel_one h]),
      z,fun j => (k j).trans (precision N)⟩
  exact (count f).trans_eq (by unfold widthFor; ring)

theorem plus_bound (h : |v-α*u| ≤ x) (k : |z-α*y| ≤ B) :
    |v+z-α*(u+y)| ≤ x+B := by
  rw [mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem scale_bound (h : |v-α*u| ≤ x) (i : ℕ) : |i*v-α*(i*u)| ≤ i*x := by
  rw [mul_left_comm α,← mul_sub,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Torus.SixGap
end FeedbackProof
end
