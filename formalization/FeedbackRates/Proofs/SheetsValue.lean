module

public import FeedbackRates.Proofs.SheetsIndex
public import FeedbackRates.Proofs.RadicalHeight

/-!
# The scalar value of a Laurent sum on simultaneous positive roots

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

open Estimate (included)
variable {r : Fin 4 → A} {g : G}

def term (r : Fin 4 → A) (u : Cell) := ∏ j, r j ^ u j

def sample (w : ι → Cell) (c : ι → ℤ) (r : Fin 4 → A) := ∑ i, c i * term r (w i)

def shrink (t : Fin 4 → ℝ) (b : ℕ) : Fin 4 → ℝ := fun j => t j / b

theorem entry (a : ∀ j, g (r j) = r j) (e : marked b t r) (u : Cell) :
    included g (term r u) = ↑(exp (coordinate (shrink t b) u)) := by
  rw [term,map_prod,coordinate_sum,Real.exp_sum,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow,Real.exp_nat_mul,Complex.ofReal_pow]
  change (↑(g (r j)):ℂ) ^ u j = _
  rw [a j,(e j).2]
  rfl

theorem positive_value (a : ∀ j, g (r j) = r j) (e : marked b t r) (c : ι → ℤ) :
    included g (sample w c r) = ↑(atExp w (fun i => (c i:ℝ)) (shrink t b)) := by
  rw [sample,map_sum,atExp,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,map_intCast,entry a e,Complex.ofReal_mul,Complex.ofReal_intCast]

omit [Fintype ι] in
theorem common_denominator (v : 0 < b) (a : marked b t r)
    (e : Estimate.cost t B) (y : ∀ i, box T (w i)) (f : T ≤ d*b) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) ≤ exp (d*B) ∧
      (∀ i, IsIntegral ℤ ((L:A)*term r (w i))) ∧
      ∀ (g : G) i, ‖included g (term r (w i))‖ ≤ exp (d*B) := by
  let Z := fun i (j : Unit) => w i
  have u : ∀ i j l, Z i j l ≤ d*b := fun i _ l => (y i l).trans f
  obtain ⟨⟨L,h,c,q⟩,l⟩ := Estimate.paid v a e u
  exact ⟨L,h,c,fun i => q i (),fun g i => l g i ()⟩

theorem clear_value (x : ∀ i, IsIntegral ℤ ((L:A)*term r (w i))) (c : ι → ℤ) :
    IsIntegral ℤ ((L:A)*sample w c r) := by
  rw [sample,Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [mul_left_comm]
  exact (isIntegral_intCast _).mul (x i)

end Sheets
end Kummer
end FeedbackProof
end
