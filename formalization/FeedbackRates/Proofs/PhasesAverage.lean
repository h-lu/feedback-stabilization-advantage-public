module

public import FeedbackRates.Proofs.PhasesTaylor

/-!
# A simultaneous weighted bound for all conjugate sums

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

def mass (c : ι → ℤ) : ℝ := ∑ i, (c i:ℝ)^2

theorem mass_nonneg (c : ι → ℤ) : 0 ≤ mass c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_pos (h : ∃ i, c i ≠ 0) : 0 < mass c := by
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩

omit [Fintype κ] in
theorem term_bound (p : 0 < B) (e : vanish F c X o) (h : κ) (j : ℕ) :
    ‖term F c X B o j h‖ ≤ budget B j * ‖moment F c (fun i => X i / B) j h‖ := by
  have g : 0 ≤ gain B (o h) := le_trans zero_le_one (le_max_left _ _)
  unfold term
  rcases lt_or_ge j (o h) with a|a
  · rw [e _ _ a,zero_div,mul_zero,norm_zero]
    unfold budget
    positivity
  rw [scaled_moment p,norm_mul,norm_div,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_of_nonneg g,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  convert mul_le_mul_of_nonneg_right (gain_bound p a)
    (norm_nonneg (moment F c (fun i => X i / B) j h)) using 1
  ring

variable [DecidableEq ι]

theorem unit_moment (p : orth F) (bnd : ∀ i, |X i| ≤ 1) (j : ℕ) :
    energy (moment F c X j) ≤ Fintype.card κ * mass c := by
  rw [moment,parseval p]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [norm_mul,Complex.norm_intCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) <|
    pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg _) (bnd _))

theorem average (p : orth F) (hp : 0 < B) (bnd : ∀ i, |X i| ≤ B)
    (e : vanish F c X o) : energy (scaled F c X B o) ≤
      (2 * exp (2*B))^2 * (Fintype.card κ * mass c) := by
  refine energy_series (a := term F c X B o) (fun _ => expansion _) (sum_budget _)
    (fun j => by unfold budget; positivity) ?_ (mul_nonneg (by positivity) (mass_nonneg _))
  intro j
  have q : ∀ i, |X i / B| ≤ 1 := fun i => by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact bnd _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (unit_moment (c := c) p q j) (sq_nonneg _))
  rw [energy,energy,Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => (pow_le_pow_left₀
    (norm_nonneg _) (term_bound hp e h j) 2).trans_eq (mul_pow _ _ _)

end Phases
end Kummer
end FeedbackProof
end
