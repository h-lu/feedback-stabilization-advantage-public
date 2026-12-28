module

public import FeedbackRates.Proofs.PatchSequence

/-!
# Asymptotic propagation of any fixed order to a rational logarithm table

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

def propagation (t : Fin 4 → ℝ) : Prop :=
  ∀ R : ℕ, ∀ᶠ n : ℕ in atTop, ∀ c : Cube n → ℝ, valid n c →
    moments (sites n) (shift (sites n) c t) R

theorem cone.propagation (y : cone t) (u : t 0 ≠ 0)
    (a : ∀ i, rationalExp (t i)) (p : poly_measure (t 1/t 0)) : propagation t := by
  obtain ⟨B,f⟩ := cost.exists_bound a
  intro R
  obtain ⟨M,g⟩ := gap.exists_of_measure p R
  filter_upwards [sites.parameter,eventually_length R (t 1/t 0),eventually_room R M B]
    with n d h r c v
  obtain ⟨K,o,e⟩ := r
  have b := d.1.trans (Real.exp_le_exp.mpr (show (n:ℝ)^6 ≤ 2*(n:ℝ)^6 by
    linarith [show 0 ≤ (n:ℝ)^6 by positivity]))
  exact moments.transport u y f (sites.small n) b v zero_le_one g h e o

theorem propagation.taylor (p : propagation t) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Cube n → ℝ, valid n c →
      ∀ x y : ℝ, ∑ i, c i * exp (coordinate t (sites n i)) *
        linear (sites n i) x y ^ j = 0 := by
  filter_upwards [p (j+1)] with n h c v x y
  exact (h c v).real (Nat.lt_succ_self _) x y

theorem propagation.value (p : propagation t) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Cube n → ℝ, valid n c → atExp (sites n) c t = 0 := by
  filter_upwards [p.taylor 0] with n h c v
  simpa only [atExp,pow_zero,mul_one] using h c v 0 0

theorem propagation.simultaneous {τ : Type} [Finite τ] {v : τ → Fin 4 → ℝ}
    (p : ∀ i, propagation (v i)) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Cube n → ℝ, valid n c ∧
      ∀ i, moments (sites n) (shift (sites n) c (v i)) R := by
  have b := eventually_all.mpr fun i => p i R
  filter_upwards [supply,b] with n h g
  obtain ⟨c,u⟩ := h
  exact ⟨c,u,fun i => g i c u⟩

end LogMatrix.Patch
end FeedbackProof
end
