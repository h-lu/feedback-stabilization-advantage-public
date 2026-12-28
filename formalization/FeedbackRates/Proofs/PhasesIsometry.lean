module

public import FeedbackRates.Proofs.SheetsCriterion

/-!
# The energy identity for rectangular Fourier tables with distinct labels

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

variable [Fintype κ] {F : ι → κ → ℂ}

def applyTable (F : ι → κ → ℂ) (x : ι → ℂ) (h : κ) := ∑ i, x i * F i h

def orth (F : ι → κ → ℂ) [DecidableEq ι] : Prop :=
  ∀ i j, ∑ h, F i h * conj (F j h) = if i = j then (Fintype.card κ:ℂ) else 0

theorem square (y : κ → ℂ) : (energy y:ℂ) = ∑ h, y h * conj (y h) := by
  simp [energy,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

omit [Fintype κ] in
theorem factor (F : ι → κ → ℂ) (x : ι → ℂ) (h : κ) :
    applyTable F x h * conj (applyTable F x h) =
      ∑ i, ∑ j, (x i * conj (x j)) * (F i h * conj (F j h)) := by
  simp only [applyTable,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq ι]

theorem parseval (p : orth F) (x : ι → ℂ) :
    energy (applyTable F x) = Fintype.card κ * energy x := by
  apply Complex.ofReal_injective
  rw [square,Complex.ofReal_mul,Complex.ofReal_natCast,square,Finset.mul_sum]
  simp_rw [factor]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,p i]
  simp [mul_comm]

variable [Fintype ρ] [DecidableEq ρ] {z : A}

open Window.Fourier

def phaseTable (z : A) (v : ι → ρ → Fin b) (i : ι) (h : ρ → Fin b) :=
  included 1 (char z (v i) h)

omit [Fintype ι] in
theorem orthogonal (u : IsPrimitiveRoot z b) (p : 0 < b)
    {v : ι → ρ → Fin b} (e : Function.Injective v) :
    orth (phaseTable z v) := by
  intro i j
  have w := congrArg (included 1) (Window.Fourier.orthogonality u (v i) (v j))
  simp only [map_sum,map_mul,map_inv₀,Complex.inv_eq_conj (char_norm u p 1 _ _),e.eq_iff] at w
  simpa [phaseTable,apply_ite (included 1)] using w

end Phases
end Kummer
end FeedbackProof
end
