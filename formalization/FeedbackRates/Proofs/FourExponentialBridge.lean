module

public import FeedbackRates.Proofs.Model

/-!
# Specializing the four exponentials statement to rational logarithms

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

/-- The full complex theorem needed for the specialization below. -/
def FourExponentials : Prop :=
  ∀ z w : Fin 2 → ℂ, LinearIndependent ℚ z → LinearIndependent ℚ w →
    ∃ i j, Transcendental ℚ (Complex.exp (z i * w j))

def Rigidity : Prop :=
  ∀ x y u v : ℚ, 1 < x → 1 < y → 1 < u → 1 < v →
    Real.log u / Real.log x = Real.log v / Real.log y →
    Irrational (Real.log u / Real.log x) → ∃ q : ℚ, Real.log x / Real.log y = q

theorem independent_logs {x y : ℝ} (hy : y ≠ 0) (h : Irrational (x/y)) :
    LinearIndependent ℚ ![(x:ℂ),(y:ℂ)] := by
  rw [linearIndependent_fin2]
  change (y:ℂ) ≠ 0 ∧ ∀ q : ℚ, q • (y:ℂ) ≠ x
  refine ⟨by exact_mod_cast hy,fun q eq => h ⟨q,?_⟩⟩
  apply Eq.symm
  rw [div_eq_iff hy]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_ratCast]
  rw [Rat.smul_def] at eq
  exact eq.symm

theorem alg_exp {x : ℝ} {q : ℚ} (h : 1 < q) (e : x = log q) :
    IsAlgebraic ℚ (Complex.exp (x:ℂ)) := by
  have g : 0 < (q:ℝ) := by exact_mod_cast (one_pos.trans h)
  rw [e,← Complex.ofReal_exp,Real.exp_log g,Complex.ofReal_ratCast]
  exact isAlgebraic_ratCast ℚ q

theorem rigidity_of_four (four : FourExponentials) : Rigidity := by
  intro x y u v hx hy hu hv e t
  have a : 0 < log x := Real.log_pos (by exact_mod_cast hx)
  have b : 0 < log y := Real.log_pos (by exact_mod_cast hy)
  by_contra g
  have m := independent_logs (x := log u/log x) (y := 1) one_ne_zero (by simpa using t)
  have n := independent_logs (x := log x) b.ne' (fun ⟨q,f⟩ => g ⟨q,f.symm⟩)
  obtain ⟨i,j,h⟩ := four _ _ m n
  apply h
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.zero_eta,Fin.mk_one,← Complex.ofReal_mul,one_mul]
  · exact alg_exp hu (div_mul_cancel₀ _ a.ne')
  · exact alg_exp hv (by rw [e,div_mul_cancel₀ _ b.ne'])
  · exact alg_exp hx rfl
  exact alg_exp hy rfl

end LogTest
end FeedbackProof
end
