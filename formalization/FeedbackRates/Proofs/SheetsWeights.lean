module

public import FeedbackRates.Proofs.SheetsSupply
public import FeedbackRates.Proofs.QuadraticLine
public import FeedbackRates.Proofs.FiniteFourier

/-!
# Collecting exponents for simultaneous integral transforms of the logarithms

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

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}

def transform (E : Fin 4 → ρ → ℕ) (f : ρ → ℝ) : Fin 4 → ℝ :=
  fun j => ∑ i, E j i * f i

def productAt {R : Type} [CommMonoid R] (r : ρ → R) (v : ρ → ℕ) :=
  ∏ i, r i ^ v i

def change (E : Fin 4 → ρ → ℕ) (r : ρ → A) : Fin 4 → A := fun j => productAt r (E j)

def powers (E : Fin 4 → ρ → ℕ) (u : Cell) : ρ → ℕ := fun i => ∑ j, E j i * u j

theorem combine (E : Fin 4 → ρ → ℕ) (r : ρ → A) (u : Cell) :
    term (change E r) u = productAt r (powers E u) := by
  simp only [term,change,productAt,powers,← Finset.prod_pow,← Finset.prod_pow_eq_pow_sum,
    ← pow_mul]
  rw [Finset.prod_comm]

theorem exp_transform (E : Fin 4 → ρ → ℕ) (f : ρ → ℝ) (j : Fin 4) :
    exp (transform E f j) = productAt (fun i => exp (f i)) (E j) := by
  simp only [transform,Real.exp_sum,Real.exp_nat_mul,productAt]

theorem rational_transform (E : Fin 4 → ρ → ℕ) (h : ∀ i, exp (f i) = q i) (j : Fin 4) :
    exp (transform E f j) = productAt q (E j) := by
  simp only [exp_transform,productAt,h,Rat.cast_prod,Rat.cast_pow]

theorem mark_change (h : marked b f r) (E : Fin 4 → ρ → ℕ) :
    marked b (transform E f) (change E r) := by
  intro j
  constructor
  · exact Finset.prod_induction _ (Kummer.pure b) (fun _ _ => Kummer.pure.mul)
      (Kummer.pure.one b) fun i _ => (h i).1.pow _
  change (↑(∏ i, r i ^ E j i):ℂ) = _
  rw [IntermediateField.coe_prod,transform,Finset.sum_div,Real.exp_sum,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [IntermediateField.coe_pow,(h i).2,← Complex.ofReal_pow,← Real.exp_nat_mul,
    mul_div_assoc]

end Sheets
end Kummer
end FeedbackProof
end
