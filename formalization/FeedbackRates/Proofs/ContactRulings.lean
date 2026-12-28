module

public import FeedbackRates.Proofs.PatchJet

/-!
# Moments of powers transverse to a quadratic cone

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

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


def weight (w : ι → Cell) (c : ι → ℝ) (e : ℕ) (i : ι) :=
  c i * (w i 3 : ℝ)^e

def depth (w : ι → Cell) (c : ι → ℝ) (L R : ℕ) :=
  ∀ e < R, moments w (weight w c e) L

def along (p : Cell) (z : ℝ) : ℝ := p 1 + p 3*z

def across (p : Cell) (z : ℝ) : ℝ := p 0 + p 2*z

theorem expand (p : Cell) (x z : ℝ) :
    linear p x z = across p z + along p z*x := by
  unfold linear across along
  ring

theorem drift (h : moments w c L) (l : j+1 < L)
    (x z : ℝ) : ∑ i, c i * along (w i) z * linear (w i) x z ^ j = 0 := by
  have v : ∀ p : ℝ, ∑ i, c i * (across (w i) z + along (w i) z*p)^(1+j) = 0 := by
    intro p
    simp_rw [← expand]
    exact h.real (by omega) p z
  simp_rw [expand]
  simpa only [pow_one] using differentiate_many (j:=1) (k:=j) v x

theorem weighted_along (h : depth w c L R) (m : e+r < R) (l : j+r < L)
    (x z v : ℝ) :
    ∑ i, weight w c e i * along (w i) v ^ r * linear (w i) x z ^ j = 0 := by
  induction r generalizing e j x z with
  | zero =>
    simpa only [pow_zero,mul_one] using (h e (by omega)).real (j:=j) (by omega) x z
  | succ r ih =>
    let f (i : ι) := weight w c e i * along (w i) v ^ r
    have y : moments w f (j+1+1) := by
      intro k a b
      have := k.isLt
      exact ih (j:=k.val) (e:=e) (by omega) (by omega) a.val b.val
    have a := drift y (j:=j) (by omega) x z
    have b := ih (e:=e+1) (j:=j) (by omega) (by omega) x z
    refine (show _ = _ + (v-z)*_ from ?_).trans (show
      (∑ i, f i * along (w i) z * linear (w i) x z ^ j) +
      (v-z)*(∑ i, weight w c (e+1) i * along (w i) v ^ r * linear (w i) x z ^ j) = 0
      by rw [a,b,mul_zero,zero_add])
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,weight,pow_succ,along]
    ring

end Contact
end LogMatrix.Patch
end FeedbackProof
end
