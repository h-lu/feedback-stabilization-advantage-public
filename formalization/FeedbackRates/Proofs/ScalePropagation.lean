module

public import FeedbackRates.Proofs.ScaleWindow

/-!
# A simultaneous logarithmically enlarged order for a common ratio

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

open Polynomial
variable {p : ι → ℤ[X]} {α M σ D : ℝ} {j : ℕ}

open Spectrum
variable {L : ℕ} {A : ℝ}

open Spectrum.Level
namespace Dyadic
variable {J r : ℕ}

theorem propagation (k : Transcendental ℚ α) (b : 0 ≤ B)
    (v : 3072*(1+(5+2*B)) ≤ (J:ℝ)) :
    ∃ᶠ r : ℕ in atTop, (∃ d, allowed (power r) d) ∧ ∀ t : Fin 4 → ℝ, t 0 ≠ 0 →
      t 1/t 0 = α → cone t → cost B t → transfers t (power r) (order J r) := by
  have f := frequent k (by positivity : 0 ≤ 5+2*B) v
  refine (f.and_eventually ((room J b).and
    (grow.eventually (integer_supply.and (sites.parameter.and (width α)))))).mono ?_
  rintro r ⟨c,⟨K,e,u⟩,i,d,l⟩
  refine ⟨i,fun t n a y g => ?_⟩
  apply controlled.move n y g d.1 (by positivity : 0 ≤ (r:ℝ)/2) _ _ u e
  · rwa [a]
  · rw [a]
    exact l _ (order_le J r)

theorem exists_order (u : t 0 ≠ 0) (y : cone t) (v : ∀ i, rationalExp (t i))
    (k : Transcendental ℚ (t 1/t 0)) :
    ∃ J : ℕ, 0 < J ∧ ∃ᶠ r : ℕ in atTop, (∃ d, allowed (power r) d) ∧
      transfers t (power r) (order J r) := by
  obtain ⟨B,g⟩ := cost.exists_bound v
  have b := g.1
  obtain ⟨j,e⟩ := exists_nat_gt (3072*(1+(5+2*B)))
  have a : 0 < (j:ℝ) := lt_trans (by positivity) e
  exact ⟨j,by exact_mod_cast a,(propagation k b e.le).mono
    fun _ h => ⟨h.1,h.2 t u rfl y g⟩⟩

theorem dominates (J L : ℕ) (j : 0 < J) :
    ∀ᶠ r : ℕ in atTop, L*power r ≤ order J r := by
  filter_upwards [eventually_ge_atTop (J*L)] with r g
  rw [order,Nat.le_div_iff_mul_le j]
  rw [mul_comm _ J,← mul_assoc]
  exact Nat.mul_le_mul_right _ g

end Dyadic

end LogMatrix.Patch
end FeedbackProof
end
