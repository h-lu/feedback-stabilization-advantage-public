module

public import FeedbackRates.Proofs.PhasesAverage

/-!
# Converting the weighted energy estimate into a product bound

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
variable {X : ι → ℝ} {o : κ → ℕ}

theorem geometric (p : 0 < B) {f : κ → ℝ} (nf : ∀ i, 0 ≤ f i)
    (e : ∑ i, f i ≤ Fintype.card κ * B) :
    (∏ i, f i) ≤ B ^ Fintype.card κ := by
  rw [← div_le_one (pow_pos p _)]
  have q : ∑ i, f i / B ≤ Fintype.card κ := by
    rw [← Finset.sum_div,div_le_iff₀ p]
    exact e
  rw [← Finset.card_univ,← Finset.prod_const,← Finset.prod_div_distrib]
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => div_nonneg (nf i) p.le)
    (g := fun i => exp (f i/B-1)) (fun i _ => ?_)) ?_
  · exact (sub_add_cancel _ _).symm.trans_le (Real.add_one_le_exp _)
  rw [← Real.exp_sum,Finset.sum_sub_distrib,Real.exp_le_one_iff]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sub_nonpos] using q

variable [DecidableEq ι]

theorem gain_product (p : orth F) (hp : 0 < B) (bnd : ∀ i, |X i| ≤ B)
    (e : vanish F c X o) (z : ∃ i, c i ≠ 0)
    (v : 1 ≤ exp B ^ Fintype.card κ * ∏ h, ‖evalExp F c X h‖) :
    (∏ h, gain B (o h))^2 ≤ ((2 * exp (3*B))^2 * mass c) ^ Fintype.card κ := by
  have mp := mass_pos z
  have u := average p hp bnd e
  rw [mul_left_comm] at u
  have w := geometric (by positivity) (fun h => sq_nonneg ‖scaled F c X B o h‖) u
  refine (le_mul_of_one_le_right (sq_nonneg (∏ h, gain B (o h))) (one_le_pow₀ v (n := 2))).trans ?_
  convert mul_le_mul_of_nonneg_left w (sq_nonneg (exp B ^ Fintype.card κ)) using 1
  · have g (h : κ) : 0 ≤ gain B (o h) := le_trans zero_le_one (le_max_left _ _)
    simp only [scaled,norm_mul,Complex.norm_real,Real.norm_of_nonneg (g _),
      Finset.prod_pow,Finset.prod_mul_distrib]
    ring
  · rw [← pow_mul,pow_mul',← mul_pow]
    congr 1
    rw [show 3 * B = B + 2 * B by ring,Real.exp_add]
    ring

end Phases
end Kummer
end FeedbackProof
end
