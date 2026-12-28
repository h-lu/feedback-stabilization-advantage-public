module

public import FeedbackRates.Proofs.IntegralFrequencies
public import FeedbackRates.Proofs.RationalPowers

/-!
# Transcendence of irrational logarithm ratios of positive rationals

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

variable {α β : ℝ} {X Y Z U V W : ℚ}

open scoped IntermediateField

theorem integral_power (p : rationalExp x) (w : ℤ) : rationalExp (w*x) := by
  obtain ⟨b,e⟩ := p
  refine ⟨b^w,?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.exp_int_mul,
    ← Complex.ofReal_exp,e,Rat.cast_zpow,Complex.ofReal_zpow]

theorem transcendental (h : Irrational α) (k : x ≠ 0)
    (p : rationalExp x) (q : rationalExp (α*x)) : Transcendental ℚ α := by
  intro alg
  obtain ⟨w,n,r⟩ := integral_scale alg
  let a := (w:ℝ)*α
  let K := ℚ⟮a⟯
  have r' : IsIntegral ℚ a := r.tower_top
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional r'
  let z : K := ⟨a,IntermediateField.mem_adjoin_simple_self ℚ a⟩
  have hz : IsIntegral ℤ z :=
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) (K.val.restrictScalars ℤ).injective).mp r
  have ee : K.val ∘ ![z,1] = ![a,1] := by
    ext i
    fin_cases i <;> simp [z]
  refine no_independent (f := ![z,1]) (φ := K.val) (u := fun _ => x) ?_ ?_ ?_ ?_
  · rw [ee]
    exact logs_indep one_ne_zero (by rw [div_one]; exact h.intCast_mul n)
  · intro i
    fin_cases i
    · exact hz
    exact isIntegral_one
  · apply Fintype.linearIndependent_iff.mpr
    intro g e i
    fin_cases i
    simpa [Fin.sum_univ_one,Rat.smul_def,k] using e
  intro i j
  fin_cases i
  · change rationalExp (((w:ℝ)*α)*x)
    rw [mul_assoc]
    exact integral_power q w
  change rationalExp (K.val 1*x)
  rwa [map_one,one_mul]

theorem rational_log (p : 1 < X) : rationalExp (log X) :=
  ⟨X,Real.exp_log (by exact_mod_cast one_pos.trans p)⟩

theorem log_ratio (p : 1 < X) (q : 1 < U) (t : Irrational (log U / log X)) :
    Transcendental ℚ (log U / log X) := by
  have k := (Real.log_pos (show (1:ℝ) < X by exact_mod_cast p)).ne'
  exact transcendental t k (rational_log p) (by rw [div_mul_cancel₀ _ k]; exact rational_log q)

end LogMatrix
end FeedbackProof
end
