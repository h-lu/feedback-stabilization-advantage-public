module

public import FeedbackRates.Proofs.PatchInteger

/-!
# An integer-array obstruction and a sufficient separation statement for logarithm rigidity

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

open LogTest
variable {q : Query} {u : ι → ℤ}

def reads (q : Query) (w : ι → Cell) (u : ι → ℤ) (R : ℕ) : Prop :=
  ∀ j x y : Fin R,
    ∑ i, (u i:ℚ) * power q (w i) * (sample (w i) x.val y.val:ℚ)^j.val = 0

theorem reads.real :
    reads q w u R ↔ tests q w (fun i => (u i:ℝ)) R := by
  unfold reads tests moments
  refine forall_congr' fun j => forall_congr' fun x => forall_congr' fun y => ?_
  rw [← Rat.cast_eq_zero (α:=ℝ)]
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast,sample.cast]

def passes (q : Query) (R n : ℕ) :=
  ∀ d, allowed n d → reads q (sites n) d R

theorem eventually_passes (h : queryData q) (e : exceptionAt q) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, passes q R n := by
  filter_upwards [necessary_tests q h e R] with n v d r
  exact reads.real.mpr (v _ r.valid)

theorem simultaneous {τ : Type} [Finite τ] (v : τ → Query)
    (h : ∀ i, queryData (v i)) (e : ∀ i, exceptionAt (v i)) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, (∃ d, allowed n d) ∧ ∀ i, passes (v i) R n :=
  integer_supply.and (eventually_all.mpr (fun i => eventually_passes (h i) (e i) R))

def separates :=
  ∀ q, queryData q → ¬ test q →
    ∃ R : ℕ, ∃ᶠ n : ℕ in atTop, ∃ d, allowed n d ∧ ¬ reads q (sites n) d R

theorem of_separation (v : separates) : Rigidity := by
  rw [rigidity_iff]
  intro q h e
  obtain ⟨R,l⟩ := v q h e.2
  obtain ⟨n,⟨d,r,y⟩,k⟩ := (l.and_eventually (eventually_passes h e R)).exists
  exact y (k d r)

end LogMatrix.Patch
end FeedbackProof
end
