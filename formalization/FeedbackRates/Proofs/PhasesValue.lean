module

public import FeedbackRates.Proofs.PhasesRotation

/-!
# Integrality and nonvanishing with distinct exponent labels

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

def value (v : ι → ρ → ℕ) (r : ρ → A) (c : ι → ℤ) := ∑ i, c i * productAt r (v i)

theorem nonzero (a : marked b f r) (e : moves r b)
    (s : Function.Injective (label b ∘ v)) (w : ∃ i, c i ≠ 0) :
    value v r c ≠ 0 := by
  classical
  intro h
  obtain ⟨i,j⟩ := w
  have q := isolate e (show relation v r c from h) (label b (v i))
  have l : ∀ j, label b (v j) = label b (v i) ↔ j = i := fun _ => s.eq_iff
  simp only [l,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at q
  exact mul_ne_zero (by exact_mod_cast j) (pure_product a _).1 q

omit [DecidableEq ρ] in
theorem clear (a : marked b f r) (p : Estimate.cost f B) (h : ∀ i j, v i j ≤ d*b) :
    ∃ m : ℕ, 0 < m ∧ m ≤ exp (d*B) ∧ IsIntegral ℤ (m * value v r c) := by
  obtain ⟨m,l,u,x⟩ := (paid (a := fun i (_ : Unit) => v i) (NeZero.pos b) a p
    (D := d) (fun i _ j => h i j)).1
  refine ⟨m,l,u,?_⟩
  rw [value,Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [mul_left_comm]
  exact (isIntegral_intCast _).mul (x i ())

omit [DecidableEq ρ] [NeZero b] in
theorem product_value (a : marked b f r) (w : ρ → ℕ) :
    included 1 (productAt r w) = exp (pairing b f w) := by
  change (↑(productAt r w:A):ℂ) = _
  simp only [productAt,IntermediateField.coe_prod,IntermediateField.coe_pow,
    pairing,Real.exp_sum,Real.exp_nat_mul,Complex.ofReal_prod,Complex.ofReal_pow,
    fun i => (a i).2]

omit [DecidableEq ρ] in
theorem orbit_value (a : marked b f r) (u : IsPrimitiveRoot z b) (e : acts z r g) (h : ρ → Fin b) :
    included (g h) (value v r c) =
      evalExp (phaseTable z (label b ∘ v)) c (pairing b f ∘ v) h := by
  change included 1 (g h (value v r c)) = _
  rw [value,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_intCast,translate u.pow_eq_one h (g h) (e h),map_mul,map_intCast,map_mul,
    product_value a]
  simp only [phaseTable,Function.comp_apply]
  ring

end Phases
end Kummer
end FeedbackProof
end
