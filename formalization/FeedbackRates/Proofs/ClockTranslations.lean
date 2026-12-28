module

public import FeedbackRates.Proofs.ClockFactors

/-!
# Uniform separation of every nontrivial translate of the quadratic form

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

def lifted (t : ι → ℝ) (s : ι → ℤ) := (fun i => (s i:ℂ)) + normalized t

theorem translate_formula (q : Shape ι) (e : q.quad t = 0) (s : ι → ℤ) :
    q.quad (lifted t s) = ((q.quad (R:=ℤ) s):ℂ) + ((q.cross (R:=ℝ) (fun i => (s i:ℝ)) t):ℂ) / theta := by
  rw [lifted,q.quad_add,q.normalized_quad,e,Complex.ofReal_zero,zero_div,add_zero]
  congr 1
  · simp [Shape.quad]
  simp only [Shape.cross,normalized,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_intCast,mul_div_assoc',add_div,sub_div]

theorem translate_real (q : Shape ι) (e : q.quad t = 0) (s : ι → ℤ) :
    (q.quad (lifted t s)).re = ((q.quad (R:=ℤ) s) : ℝ) := by
  rw [translate_formula q e,Complex.add_re,Complex.div_re]
  simp [theta]

theorem translate_integer (q : Shape ι) (e : q.quad t = 0) (h : q.quad s ≠ 0) :
    1 ≤ ‖q.quad (lifted t s)‖ := by
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [translate_real q e,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast Int.natAbs_pos.mpr h

theorem translate_polar (q : Shape ι) (e : q.quad t = 0) (h : q.quad s = 0) :
    ‖q.quad (lifted t s)‖ = |q.cross (fun i => (s i:ℝ)) t| / ‖theta‖ := by
  rw [translate_formula q e,h,Int.cast_zero,zero_add,norm_div,Complex.norm_real,Real.norm_eq_abs]

theorem translate_gap (q : Shape ι) (p : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) (e : q.quad t = 0) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ s : ι → ℤ,
      (∀ i, (s i).natAbs ≤ n) → touches q s → C ≤ n^k * ‖q.quad (lifted t s)‖ := by
  obtain ⟨k,r⟩ := cross_gap q p u e
  have b := norm_pos_iff.mpr theta_ne
  have h := abs_pos.mpr (u.ne_zero q.a)
  refine ⟨k,min 1 (|t q.a| / (exp 1^k * ‖theta‖)), by positivity,fun {n} np s m l => ?_⟩
  by_cases v : q.quad s = 0
  · refine le_trans (min_le_right _ _) ?_
    rw [translate_polar q e v,div_le_iff₀ (by positivity)]
    have z := r np s m v l
    rw [mul_pow] at z
    exact z.trans (le_of_eq (by field_simp))
  exact le_trans (min_le_left _ _) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast np)) (translate_integer q e v))

end Clock

end Kummer
end FeedbackProof
end
