module

public import FeedbackRates.Proofs.PhasesNorm

/-!
# Integer cyclotomic tests for the order at each separate phase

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

namespace Phases
open Estimate (included energy)
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T J L K : ℕ} {H B Y R : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
open Sheets Estimate
variable [DecidableEq ρ] [NeZero b] {z : A} {g : (ρ → Fin b) → G}

open Polynomial

def angle (y h : ρ → Fin b) : ℕ := (∑ i, (y i).val * (h i).val) % b

def testPolynomial (v : ι → ρ → ℕ) (c : ι → ℤ) (h : ρ → Fin b) : ℤ[X] :=
  ∑ i, monomial (angle (label b (v i)) h) (c i)

omit [NeZero b] [DecidableEq ρ] in
theorem character (l : z^b = 1) (y h : ρ → Fin b) :
    z ^ angle y h = Window.Fourier.char z y h := by
  rw [angle,Window.power_reduction l,Window.Fourier.char,← Finset.prod_pow_eq_pow_sum]
  simp only [pow_mul]

omit [DecidableEq ρ] in
theorem evaluation (u : IsPrimitiveRoot z b) {h : ρ → Fin b}
    (t : cyclotomic b ℤ ∣ testPolynomial v c h) :
    ∑ i, (c i:ℂ) * phaseTable z (label b ∘ v) i h = 0 := by
  have n : eval₂ (Int.castRingHom A) z (testPolynomial v c h) = 0 := by
    obtain ⟨q,w⟩ := t
    rw [w,eval₂_mul,← eval_map,map_cyclotomic,IsRoot.def.mp
      (u.isRoot_cyclotomic (NeZero.pos b)),zero_mul]
  simp only [testPolynomial,eval₂_finsetSum,eval₂_monomial,character u.pow_eq_one] at n
  simpa [phaseTable] using congrArg (included 1) n

end Phases
end Kummer
end FeedbackProof
end
