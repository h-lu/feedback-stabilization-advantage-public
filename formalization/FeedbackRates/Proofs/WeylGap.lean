module

public import FeedbackRates.Proofs.WeylIntegers

/-!
# A first-degree height loss suffices for separating all distinct labels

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

theorem shift_bound (a : box L H) (b : box L J) (i : ι) : |shift H J i| ≤ L := by
  have v : (H i:ℝ) ≤ L := by exact_mod_cast a i
  have w : (J i:ℝ) ≤ L := by exact_mod_cast b i
  rw [shift,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (H i),Nat.cast_nonneg (α:=ℝ) (J i)]

theorem mix_bound (a : box L H) (b : box L J) (t : ι → ℝ) (i j : ι) :
    mix t H J i j ≤ (|t i|+|t j|)*L := by
  rw [mix]
  refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (shift_bound a b i)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_right (shift_bound a b j) (abs_nonneg _))) ?_
  exact le_of_eq (by ring)

theorem power_gap (p : 0 < n) (a : x ≤ K) (b : y ≤ K) (e : 0 ≤ K) :
    |exp x - exp y| ≤ |exp (x/n) - exp (y/n)| * n * exp K := by
  have h := abs_pow_sub_pow_le (exp (x/n)) (exp (y/n)) n
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ (by positivity),Real.abs_exp,Real.abs_exp] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have l : max (exp (x/n)) (exp (y/n)) ≤ exp (K/n) :=
    max_le (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right a (by positivity)))
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right b (by positivity)))
  apply le_trans (b:=exp (K/n)^n)
  · exact (pow_le_pow_left₀ (by positivity) l _).trans
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by positivity)) (Nat.sub_le _ _))
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity)]

theorem scaled_gap [Fintype ι] (v : covers q) (u : LinearIndependent ℚ t)
    (p : ∀ i, rationalExp (t i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n L : ℕ} {H J : ι → ℕ}, 0 < n →
      box L H → box L J → H ≠ J → 1 ≤ exp (C*L) * n * ‖value q n t H J‖ := by
  obtain ⟨D,h,b⟩ := difference_bound v u p
  let c := (|t q.a|+|t q.b|)+(|t q.c|+|t q.d|)+1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨D+c,add_pos_of_nonneg_of_pos h hc,fun {n L H J} a i j k => ?_⟩
  have f := mix_bound i j t
  have h₁ : mix t H J q.a q.b ≤ c*L :=
    (f _ _).trans (mul_le_mul_of_nonneg_right (by
      unfold c
      linarith [abs_nonneg (t q.c),abs_nonneg (t q.d)]) (by positivity))
  have h₂ : mix t H J q.c q.d ≤ c*L :=
    (f _ _).trans (mul_le_mul_of_nonneg_right (by
      unfold c
      linarith [abs_nonneg (t q.a),abs_nonneg (t q.b)]) (by positivity))
  refine (b i j k).trans ((mul_le_mul_of_nonneg_left
    (power_gap a h₁ h₂ (by positivity)) (Real.exp_pos _).le).trans ?_)
  rw [add_mul D c,Real.exp_add]
  have h' := mul_le_mul_of_nonneg_left (modulus_gap q n t H J)
    (by positivity : 0 ≤ exp (D*L)*exp (c*L)*n)
  exact le_trans (le_of_eq (by ring)) h'

end Weyl

end Clock

end Kummer
end FeedbackProof
end
