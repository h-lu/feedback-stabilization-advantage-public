module

public import FeedbackRates.Proofs.SeriesPresentation

/-!
# Variance of centered sums on finite product spaces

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

theorem diagonal_energy [Fintype X] [Fintype ι] (d : ι → X → ℝ)
    (h : ∀ i j, j ≠ i → ∑ x, d i x * d j x = 0) :
    ∑ x, (∑ i, d i x)^2 = ∑ i, ∑ x, (d i x)^2 := by
  classical
  simp only [sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ k => h i j k)]

variable [Fintype ι] [Fintype κ]

theorem variance [DecidableEq ι] (f : κ → ℝ) (e : κ ≃ κ) (a : ∀ j, f (e j) = -f j)
    (b : ∀ j, |f j| ≤ 1) :
    ∑ x : ι → κ, (∑ i, f (x i))^2 ≤ Fintype.card (ι → κ) * (Fintype.card ι : ℝ) := by
  classical
  have v : ∀ i j : ι, j ≠ i → ∑ x : ι → κ, f (x i) * f (x j) = 0 := by
    intro i j h
    let p : (ι → κ) ≃ (ι → κ) := Equiv.piCongrRight
      (fun k => if k = i then e else Equiv.refl κ)
    have u : ∑ x : ι → κ, f (x i) * f (x j) = ∑ x : ι → κ, -(f (x i) * f (x j)) := by
      apply Fintype.sum_equiv p
      intro x
      simp [p,Pi.map,h,a]
    rw [Finset.sum_neg_distrib] at u
    linarith
  rw [diagonal_energy (fun i (x : ι → κ) => f (x i)) v]
  have u (i : ι) (x : ι → κ) : f (x i)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (b (x i)) 2
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum
    (s:=Finset.univ) (fun x _ => u i x))).trans_eq ?_
  simp [mul_comm]

omit [Fintype ι] [Fintype κ] in
theorem inflate [Fintype X] (f g : X → ℝ) {Y : ℝ}
    (h : ∑ x, f x ^ 2 ≤ Fintype.card X * Y) (e : ∀ x, |g x - f x| ≤ 1) :
    ∑ x, g x ^ 2 ≤ Fintype.card X * (2 * Y + 2) := by
  have v (x : X) : g x ^ 2 ≤ 2 * f x ^ 2 + 2 := by
    obtain ⟨a,b⟩ := abs_le.mp (e x)
    nlinarith [sq_nonneg (2*f x - g x)]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => v x)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith

omit [Fintype ι] [Fintype κ] in
theorem l1_control [Fintype X] (f : X → ℝ) {Y : ℝ} (p : 0 ≤ Y)
    (h : ∑ x, f x ^ 2 ≤ Fintype.card X * Y^2) :
    ∑ x, |f x| ≤ Fintype.card X * Y := by
  have t := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun _ => (1:ℝ)) (fun x => |f x|)
  simp only [one_mul,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one] at t
  apply le_of_sq_le_sq _ (by positivity)
  exact (t.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))).trans_eq (by ring)

omit [Fintype ι] [Fintype κ] in
theorem exceptions [Fintype X] (f : X → ℝ) {B Y : ℝ} (p : 0 ≤ B)
    (h : ∑ x, f x ^ 2 ≤ Fintype.card X * Y) (s : Finset X)
    (v : ∀ x ∈ s, B ≤ |f x|) :
    s.card * B^2 ≤ Fintype.card X * Y := by
  calc
    _ = ∑ _x ∈ s, B^2 := by simp
    _ ≤ ∑ x ∈ s, f x^2 := Finset.sum_le_sum fun x hx =>
      (pow_le_pow_left₀ p (v x hx) 2).trans_eq (sq_abs _)
    _ ≤ ∑ x, f x^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := h

end Window

end Kummer
end FeedbackProof
end
