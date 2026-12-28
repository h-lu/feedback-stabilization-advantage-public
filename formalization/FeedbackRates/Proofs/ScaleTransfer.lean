module

public import FeedbackRates.Proofs.ScaleEstimates

/-!
# A linearly increasing number of moments on arbitrarily large scales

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

def transfers (t : Fin 4 → ℝ) (n R : ℕ) :=
  ∀ c : Cube n → ℝ, valid n c → moments (sites n) (shift (sites n) c t) R

theorem controlled.move (u : t 0 ≠ 0) (y : cone t) (f : cost B t)
    (num : (Fintype.card (Cube n):ℝ) ≤ exp ((n:ℝ)^6)) (s : 0 ≤ σ)
    (g : controlled (t 1/t 0) R ((5+2*B)*(n:ℝ)^6) D)
    (h : ∀ j < R, length (n^6) R (t 1/t 0) ^ j ≤ exp ((n:ℝ)^6))
    (o : 2*(2*(n:ℝ)^6)+(n:ℝ)^6+(1+exp σ)*((n^6:ℕ)*B)+D < σ*K)
    (e : K+R ≤ n^7) : transfers t n R := by
  intro c r
  have b := num.trans (Real.exp_le_exp.mpr (show (n:ℝ)^6 ≤ 2*(n:ℝ)^6 by
    linarith [show 0 ≤ (n:ℝ)^6 by positivity]))
  rw [show (5+2*B)*(n:ℝ)^6 = 2*(n:ℝ)^6+(2*(n:ℝ)^6+2*((n^6:ℕ)*B))+(n:ℝ)^6 by
    push_cast; ring] at g
  exact controlled.shifted u y f (sites.small n) b r s g h o e

theorem linear_propagation (u : t 0 ≠ 0) (y : cone t) (v : ∀ i, rationalExp (t i))
    (k : Transcendental ℚ (t 1/t 0)) (l : 0 < L) :
    ∃ᶠ n : ℕ in atTop, transfers t n (L*n) := by
  obtain ⟨B,f⟩ := cost.exists_bound v
  have b := f.1
  have m := Level.sequence k (by exact_mod_cast l : 0 < (L:ℝ))
    (by positivity : 0 ≤ 5+2*B)
  obtain ⟨σ,s,h⟩ := linear_room L (192*L*((L:ℝ)+(5+2*B))) B (by positivity)
  refine (m.and_eventually (sites.parameter.and
    ((linear_length L (t 1/t 0)).and h))).mono ?_
  rintro n ⟨g,a,r,K,e,o⟩
  refine controlled.move u y f a.1 s ?_ r o e
  intro P np d
  exact g P np (by exact_mod_cast d)

end LogMatrix.Patch
end FeedbackProof
end
