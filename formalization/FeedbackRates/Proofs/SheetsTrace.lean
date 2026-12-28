module

public import FeedbackRates.Proofs.SheetsExtract

/-!
# Detecting rationality of real radicals by finite sums of conjugates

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

variable {S : Subgroup G} [Fintype (G ⧸ S)] {z : A}

def total (S : Subgroup G) [Fintype (G ⧸ S)] (z : A) := ∑ i : G ⧸ S, i.out z

theorem invariant (p : ∀ g ∈ S, g z = z) (g : G) :
    g (total S z) = total S z := by
  rw [total,map_sum]
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro i
  change (g * i.out) z = (g • i : G ⧸ S).out z
  apply Estimate.fixed_on p
  rw [QuotientGroup.out_eq']
  change g • (i.out : G ⧸ S) = g • i
  rw [QuotientGroup.out_eq']

theorem descends (p : ∀ g ∈ S, g z = z) (u : total S z ≠ 0) (h : z ≠ 0)
    (g : G) (e : ∀ a : G, g (a z / z) = a z / z) : g z = z := by
  have f : g (total S z / z) = total S z / z := by
    rw [total,Finset.sum_div,map_sum]
    exact Finset.sum_congr rfl fun j _ => e j.out
  rw [map_div₀,invariant p,div_eq_div_iff ((map_ne_zero_iff g g.injective).mpr h) h] at f
  exact (mul_left_cancel₀ u f).symm

theorem rational_of_total (v : 0 < b) (a : Kummer.pure b z)
    (p : ∀ g ∈ S, g z = z) (u : total S z ≠ 0) : constant z := by
  obtain ⟨q,k⟩ := rational_square v a fun g l =>
    descends p u a.1 g fun f => l _ (by
      rw [phase_eq a f,mul_div_cancel_right₀ _ a.1,scalar_pow])
  have e : z ∈ range (algebraMap ℚ A) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro g
    refine descends p u a.1 g fun f => ?_
    have h : (f z)^2 = z^2 := by rw [← map_pow,k,map_ratCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with j|j
    · rw [j,div_self a.1,map_one]
    rw [j,neg_div,div_self a.1,map_neg,map_one]
  obtain ⟨r,l⟩ := e
  exact ⟨r,by rw [← l]; simp⟩

theorem rational_total (S : Subgroup G) [Fintype (G ⧸ S)] (q : ℚ) :
    total S q = (Fintype.card (G ⧸ S) : A) * q := by
  simp [total]

end Sheets
end Kummer
end FeedbackProof
end
