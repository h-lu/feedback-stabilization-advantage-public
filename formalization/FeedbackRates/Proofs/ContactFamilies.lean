module

public import FeedbackRates.Proofs.ContactDirections

/-!
# All ordinary moments below the smaller of the two orders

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


def word (w : ι → Cell) (i : ι) (s : List (Fin 4)) : ℝ :=
  (s.map fun k => (w i k:ℝ)).prod

theorem product_rule {s : List (Fin 4)}
    (h : depth w c (L+s.length) (R+s.length)) :
    depth w (fun i => c i * word w i s) L R := by
  induction s generalizing c with
  | nil => simpa [word] using h
  | cons k s ih =>
    simp only [List.length_cons,← add_assoc] at h
    simpa [word,mul_assoc] using ih (direction h k)

theorem complete {s : List (Fin 4)} (h : depth w c L R) (l : s.length < L) (m : s.length < R) :
    ∑ i, c i * word w i s = 0 := by
  have b : depth w c (1+s.length) (1+s.length) := by
    intro i e j x y
    have := j.isLt
    exact (h i (by omega)).real (by omega) x.val y.val
  have y := product_rule (s:=s) (L:=1) (R:=1) b 0 zero_lt_one
  simpa [weight] using y.real (j:=0) zero_lt_one 0 0

theorem restrict (p : depth w c L R) (h : K ≤ L) (e : j ≤ R) : depth w c K j := by
  intro i v r x y
  exact (p i (v.trans_le e)).real (r.isLt.trans_le h) x.val y.val

end Contact
end LogMatrix.Patch
end FeedbackProof
end
