module

public import FeedbackRates.Proofs.WeylReal

/-!
# Common integral denominators for every translated real part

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

def box (L : ℕ) (H : ι → ℕ) := ∀ i, H i ≤ L

theorem single_cost (p : rationalExp x) :
    ∃ d : ℝ, 0 < d ∧ Zval d ∧ ∀ {m a b : ℕ}, a ≤ m → b ≤ m →
      Zval (d^m * exp (((a:ℝ)-b)*x)) := by
  have q : rationalExp (-x) := by simpa using integral_power p (-1)
  obtain ⟨d,r,v⟩ := rational_height p
  obtain ⟨e,s,w⟩ := rational_height q
  have a := v (m:=1) (n:=0) (by decide)
  have b := w (m:=1) (n:=0) (by decide)
  simp only [Nat.cast_zero,zero_mul,Real.exp_zero,mul_one,pow_one] at a b
  refine ⟨d*e,mul_pos r s,a.mul b,fun {m a b} i j => ?_⟩
  rw [mul_pow,sub_mul,sub_eq_add_neg,← mul_neg,Real.exp_add,mul_mul_mul_comm]
  exact (v i).mul (w j)

theorem pair_cost (p : ∀ i, rationalExp (t i)) (i j : ι) :
    ∃ d : ℝ, 0 < d ∧ Zval d ∧ ∀ {L : ℕ} {H J : ι → ℕ},
    box L H → box L J → Zval (d^L * exp (mix t H J i j)) := by
  obtain ⟨d,r,a,f⟩ := single_cost (p j)
  obtain ⟨e,s,b,g⟩ := single_cost (p i)
  refine ⟨d*e,mul_pos r s,a.mul b,fun {L H J} h k => ?_⟩
  rw [mix,shift,shift,mul_pow,Real.exp_add,mul_mul_mul_comm]
  exact (f (h i) (k i)).mul (g (h j) (k j))

theorem cost (q : Shape ι) (p : ∀ i, rationalExp (t i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ {L : ℕ} {H J : ι → ℕ},
      box L H → box L J →
      Zval (d^L * (exp (mix t H J q.a q.b) - exp (mix t H J q.c q.d))) := by
  obtain ⟨d,r,a,f⟩ := pair_cost p q.a q.b
  obtain ⟨e,s,b,g⟩ := pair_cost p q.c q.d
  refine ⟨d*e,mul_pos r s,fun {L H J} h k => ?_⟩
  rw [mul_sub,mul_pow,mul_comm (d^L),mul_assoc,mul_comm (e^L) (d^L),mul_assoc,sub_eq_add_neg]
  exact ((b.pow _).mul (f h k)).add (((a.pow _).mul (g h k)).neg)

theorem integer_gap (w : Zval x) (a : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨i,rfl⟩ := w
  exact_mod_cast Int.one_le_abs ((Int.cast_ne_zero (α:=ℝ)).mp a)

theorem difference_bound [Fintype ι] (v : covers q) (u : LinearIndependent ℚ t)
    (p : ∀ i, rationalExp (t i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {H J : ι → ℕ}, box L H → box L J → H ≠ J →
      1 ≤ exp (C*L) * |exp (mix t H J q.a q.b) - exp (mix t H J q.c q.d)| := by
  obtain ⟨d,r,w⟩ := cost q p
  refine ⟨|log d|,abs_nonneg _,fun {L H J} i j b => ?_⟩
  have e := integer_gap (w i j) (mul_ne_zero (pow_ne_zero _ r.ne')
    (sub_ne_zero.mpr (fun h => b (inject_mix v u (Real.exp_injective h)))))
  rw [abs_mul,abs_of_pos (pow_pos r _),← Real.exp_log r] at e
  rw [← Real.exp_nat_mul,mul_comm (L:ℝ)] at e
  exact e.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))) (abs_nonneg _))

end Weyl

end Clock

end Kummer
end FeedbackProof
end
