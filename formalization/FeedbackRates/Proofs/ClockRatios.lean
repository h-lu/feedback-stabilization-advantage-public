module

public import FeedbackRates.Proofs.ClockSeparation
public import FeedbackRates.Proofs.TorusMeasure

/-!
# Polynomial lower bounds for the two linear factors of an integral shift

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

variable {a b i j : ℤ} {s : ι → ℤ}

theorem factors (q : Shape ι) (p : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) (e : q.quad t = 0) :
    Torus.measure (t q.c / t q.a) ∧ Torus.measure (t q.d / t q.a) := by
  have h : (t q.c / t q.a) * t q.d = t q.b := by
    rw [div_mul_eq_mul_div,div_eq_iff (u.ne_zero _),mul_comm (t q.b)]
    exact (sub_eq_zero.mp e).symm
  exact Torus.both (u.ne_zero _) (irrational_pair u q.ad.symm)
    (irrational_pair u q.ac.symm) (p _) (p _) (h.symm ▸ p _)
    (by rw [div_mul_cancel₀ _ (u.ne_zero _)]; exact p _)

/-- The denominator of an approximation may have either sign. -/
theorem ratio_bounds (m : Torus.measure α) :
    ∃ k : ℕ, ∀ {n : ℕ}, 0 < n → ∀ a b : ℤ, a.natAbs ≤ n → a ≠ 0 ∨ b ≠ 0 →
      1 ≤ (exp 1 * n)^k * |(a:ℝ)*α - b| := by
  obtain ⟨M,x,v⟩ := m
  obtain ⟨k,l⟩ := exists_nat_gt M
  refine ⟨k, fun {n} p a b e w => ?_⟩
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have base : 1 ≤ exp 1 * n :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr zero_le_one) n1
  have bound (a b : ℤ) (h : 0 < a) (r : a.natAbs ≤ n) :
      1 ≤ (exp 1*n)^k * |(a:ℝ)*α - b| := by
    have j := Int.natAbs_pos.mpr h.ne'
    have j' : (1:ℝ) ≤ a.natAbs := by exact_mod_cast j
    have z : (0:ℝ) < a.natAbs := zero_lt_one.trans_le j'
    have f := v b a.natAbs j
    have g : exp (M*(1+log a.natAbs)) ≤ (exp 1 * n)^k := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < n),← Real.exp_add,← Real.exp_nat_mul,
        Real.exp_le_exp]
      exact mul_le_mul l.le (by gcongr) (by have := Real.log_nonneg j'; positivity)
        (Nat.cast_nonneg _)
    have r' : |α-(b:ℝ)/a.natAbs| ≤ |(a:ℝ)*α - b| := by
      have r'' : (a.natAbs : ℝ) = a := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h.le]
      nth_rw 1 [← r'']
      rw [show (a.natAbs:ℝ)*α - b = (a.natAbs:ℝ)*(α-b/a.natAbs) by field_simp, abs_mul,abs_of_pos z]
      exact le_mul_of_one_le_left (abs_nonneg _) j'
    have step := mul_le_mul g (f.le.trans r') (Real.exp_pos _).le (by positivity)
    rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero] at step
  rcases lt_trichotomy a 0 with x|x|x
  · have r := bound (-a) (-b) (neg_pos.mpr x) (by simpa using e)
    rw [Int.cast_neg,Int.cast_neg, show -(a:ℝ)*α - -(b:ℝ) = -(a*α-b) by ring,abs_neg] at r
    exact r
  · subst a
    have b' : 0 < b.natAbs := Int.natAbs_pos.mpr (w.resolve_left (not_not.mpr rfl))
    rw [Int.cast_zero,zero_mul,zero_sub,abs_neg,← Int.cast_abs]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ base)
      (by rw [← Int.natCast_natAbs,Int.cast_natCast]; exact_mod_cast b')
  exact bound _ _ x e

end Clock

end Kummer
end FeedbackProof
end
