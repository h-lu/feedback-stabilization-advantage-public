module

public import FeedbackRates.Proofs.SheetsValue

/-!
# Propagation to every conjugate after charging the number of distinct markings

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

theorem sample_bound (num : (Fintype.card ι:ℝ) ≤ exp H)
    (j : ∀ i, |(c i:ℝ)| ≤ exp H) (v : ∀ i, ‖included g (term r (w i))‖ ≤ exp B) :
    ‖included g (sample w c r)‖ ≤ exp (2*H+B) := by
  rw [sample,map_sum,two_mul,add_assoc,Real.exp_add,Real.exp_add]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => exp H*exp B)
    (fun i _ => ?_)).trans ?_
  · rw [map_mul,map_intCast,norm_mul,
      Complex.norm_intCast]
    exact mul_le_mul (j i) (v i) (norm_nonneg _) (Real.exp_pos _).le
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right num (by positivity)

theorem price (v : 0 < b) (a : marked b t r)
    (e : Estimate.cost t B) (y : ∀ i, box T (w i)) (f : T ≤ d*b)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (j : ∀ i, |(c i:ℝ)| ≤ exp H)
    (h : 0 ≤ H)
    (u : |atExp w (fun i => (c i:ℝ)) (shrink t b)| ≤ exp (-Y))
    (s : (b:ℝ)^4 * (2*H+2*d*B) < Y) :
    sample w c r = 0 := by
  have p := e.1
  let : NeZero b := ⟨v.ne'⟩
  obtain ⟨l,o⟩ := pins_bound a
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := common_denominator v a e y f
  by_contra z
  have A₁ (g : G) : ‖included g ((L:A)*sample w c r)‖ =
      L * ‖included g (sample w c r)‖ := by rw [map_mul,norm_mul]; simp
  have m (g : G) : ‖included g ((L:A)*sample w c r)‖ ≤ exp (2*H+2*d*B) := by
    rw [A₁,show 2*H+2*(d:ℝ)*B = d*B+(2*H+d*B) by ring,Real.exp_add]
    exact mul_le_mul h₂ (sample_bound num j (h₄ g)) (norm_nonneg _) (Real.exp_pos _).le
  have d' : (pins r).index ≤ b^4 := by simpa using o
  have r' := Estimate.price (H:=pins r) (K:=Y) (clear_value h₃ c)
    (mul_ne_zero (Nat.cast_ne_zero.mpr h₁.ne') z) m ((1:G) : G ⧸ pins r) ?_
  · exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show ((pins r).index:ℝ) ≤ b^4 by exact_mod_cast d') (by positivity)) s).not_ge r'
  intro g q
  rw [A₁,positive_value (pins_equal.mp q) a,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul h₂ u (abs_nonneg _) (Real.exp_pos _).le).trans (by
    rw [← Real.exp_add,Real.exp_le_exp]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) p])

end Sheets
end Kummer
end FeedbackProof
end
