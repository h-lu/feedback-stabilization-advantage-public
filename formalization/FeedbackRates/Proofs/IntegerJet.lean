module

public import FeedbackRates.Proofs.IntegerNorm

/-!
# An interpolation bound for algebraic integral frequencies

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

variable [Fintype ι] [Fintype κ] {φ : K →ₐ[ℚ] ℝ} {t : ι → K} {c : ι → ℝ} {u : κ → ℝ}

omit [FiniteDimensional ℚ K] in
theorem bounded_sum (num : (Fintype.card ι : ℝ) ≤ exp H)
    (b : ∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (t i)‖ ≤ B)
    (h : B^n ≤ exp H) {m : ι → ℤ} (w : ∀ i, |(m i:ℝ)| ≤ exp (3*H))
    (σ : K →ₐ[ℚ] ℂ) :
    ‖σ (∑ i, (m i:K)*t i^n)‖ ≤ exp (5*H) := by
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  have v := Finset.sum_le_card_nsmul Finset.univ
    (fun i => ‖σ ((m i:K)*t i^n)‖) (exp (3*H)*exp H) (by
      intro i _
      rw [map_mul,map_intCast,map_pow,norm_mul,norm_pow,Complex.norm_intCast]
      exact mul_le_mul (w _) ((pow_le_pow_left₀ (norm_nonneg _) (b σ _) _).trans h)
        (by positivity) (by positivity))
  rw [nsmul_eq_mul,Finset.card_univ] at v
  apply v.trans
  apply le_trans (mul_le_mul_of_nonneg_right num (by positivity))
  rw [← Real.exp_add,← Real.exp_add]
  exact le_of_eq (congrArg exp (by ring))

omit [FiniteDimensional ℚ K] in
theorem coefficients (e : 0 < a) (b : a ≤ exp H) (z : ∀ i, Zval (c i))
    (w : ∀ i, |c i| ≤ exp H) (y : ∀ i, φ (t i) * x ≤ H)
    (val : ∀ i, Zval (a*exp (φ (t i) * x))) (n : ℕ) :
    ∃ m : ι → ℤ, (∀ i, |(m i:ℝ)| ≤ exp (3*H)) ∧
      φ (∑ i, (m i:K) * t i^n) = a * jet Finset.univ (φ ∘ t) c n x := by
  unfold Zval at *
  choose m f using fun i => (Zval.mul (z i) (val i))
  refine ⟨m,fun i => ?_,?_⟩
  · rw [← f,abs_mul,abs_mul,Real.abs_exp,abs_of_pos e]
    apply (mul_le_mul (w i) (mul_le_mul b (Real.exp_le_exp.mpr (y i)) (by positivity)
      (by positivity)) (by positivity) (by positivity)).trans
    rw [← Real.exp_add,← Real.exp_add]
    exact le_of_eq (congrArg exp (by ring))
  rw [map_sum,jet,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,map_intCast,← f,Function.comp_apply]
  ring

theorem obstruction (h : 1 ≤ H) (p : 0 < B)
    (num : (Fintype.card ι : ℝ) ≤ exp H)
    (height : ∀ j, ∃ a : ℝ, 0 < a ∧ a ≤ exp H ∧ ∀ i, Zval (a*exp (φ (t i)*u j)))
    (base : ∀ i, |φ (t i)| ≤ B)
    (conj : ∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (t i)‖ ≤ B)
    (len : ∀ j, exp 1 * B * |u j| ≤ H)
    (powers : ∀ l ≤ n, B^l ≤ exp H)
    (integral : ∀ i, IsIntegral ℤ (t i))
    (ht : Function.Injective (φ ∘ t)) (hu : Function.Injective u)
    (dims : Fintype.card ι ≤ (n+1)*Fintype.card κ)
    {D : ℕ} (d : 1 ≤ (D:ℝ)) (degree : Fintype.card (K →ₐ[ℚ] ℂ) ≤ D) :
    (Fintype.card ι:ℝ) ≤ 24*(19*(D*H) + n + 1)*D := by
  by_contra! gap
  obtain ⟨c,z,w,j,l,k,e,r⟩ := short_jet ht hu dims num h p base len d gap
  obtain ⟨a,s,b,v⟩ := height j
  have y (i) : φ (t i)*u j ≤ H := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ((base i).trans <|
      le_mul_of_one_le_left p.le (Real.one_le_exp_iff.mpr zero_le_one)) (abs_nonneg _)).trans (len j)
  obtain ⟨m,f,F⟩ := coefficients (t := t) s b z w y v l
  have nz : φ (∑ i, (m i:K)*t i^l) ≠ 0 := by rw [F]; exact mul_ne_zero s.ne' e
  have g := norm_one_place φ nz (IsIntegral.sum _ fun i _ =>
    (isIntegral_intCast _).mul ((integral i).pow l)) (Real.one_le_exp_iff.mpr (by positivity))
    (bounded_sum num conj (powers l k) f)
  rw [F,abs_mul,abs_of_pos s,← Real.exp_nat_mul] at g
  have q := mul_le_mul b (r.trans (mul_le_mul_of_nonneg_left (powers l k) (by positivity)))
    (abs_nonneg _) (by positivity)
  have bad := g.trans (mul_le_mul_of_nonneg_right q (by positivity))
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff] at bad
  have l' : (Fintype.card (K →ₐ[ℚ] ℂ) : ℝ) ≤ D := by exact_mod_cast degree
  nlinarith

end LogMatrix
end FeedbackProof
end
