module

public import FeedbackRates.Proofs.PatchForce

/-!
# Propagation of weighted moments in a direction of finite polynomial measure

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

def room (K T : ℕ) (M H U B σ : ℝ) : Prop :=
  2*H+U+(1+exp σ)*(T*B) + M*(1+2*H+2*(T*B)+U) < σ*K

theorem gap.weighted_zero (g : gap α j M) (f : cost B t)
    (b : ∀ i, box T (w i)) (num : (Fintype.card ι:ℝ) ≤ exp H)
    (z : ∀ i, Zval (c i)) (l : ∀ i, |c i| ≤ exp H)
    (d : ∀ i, (p i).natDegree ≤ j) (a : ∀ i, bounded (p i) (exp U))
    (v : ∀ i, |aeval α (p i)| ≤ exp U) (s : 0 ≤ σ) (r : room K T M H U B σ)
    (h : ∀ k < K, ∑ i, c i * aeval α (p i) * coordinate t (w i)^k = 0) :
    ∀ x : ℝ, weighted w c t p x = 0 := by
  obtain ⟨δ,dp,du,A,al,e⟩ := f.coefficients b z l
  have m : |weighted w c t p α| ≤ exp (2*H + U + exp σ * (T*B) - σ*K) :=
    short_sum h num (fun i => by
      rw [abs_mul]
      exact mul_le_mul (l i) (v i) (abs_nonneg _) (Real.exp_pos _).le)
      (fun i => f.size (b i)) s
  have y := mul_le_mul du m (abs_nonneg _) (Real.exp_pos _).le
  rw [← abs_of_pos dp,← abs_mul,← e,← Real.exp_add] at y
  have u := g.force (action.degree A d) (action.control a al num) y (by unfold room at r; linarith)
  intro x
  have i := e p x
  rw [u,map_zero] at i
  exact (mul_eq_zero.mp i.symm).resolve_left dp.ne'

end LogMatrix.Patch
end FeedbackProof
end
