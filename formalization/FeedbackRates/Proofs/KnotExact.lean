module

public import FeedbackRates.Proofs.KnotPeriod

/-!
# The two finite endpoint formulae over the rationals

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y z : ℝ} {i j l n p q : ℕ}

def P (r s : ℚ) (n : ℕ) : ℚ := if r = 1 then (1-s)*n else r^n

def entry (a b r s : ℚ) (j n : ℕ) : ℚ :=
  s^j*(P r s n + (P r s (n+1) - P r s n)/(a-1)*((b^(j+1))⁻¹/a^n-1))

def finish (r s : ℚ) (p q : ℕ) (v : ℚ) : ℚ :=
  (v + s^q * (if r = 1 then (p:ℚ) else 0)) / (1 - s^q*r^p)

variable (A B R S : ℚ)

theorem cast_P (n : ℕ) : (P R S n : ℝ) = knot R S n := by
  by_cases e : R = 1
  · simp [P,knot,e]
  simp [P,knot,e,show (R:ℝ) ≠ 1 by exact_mod_cast e]

theorem cast_entry (j n : ℕ) (e : ⌊((j+1:ℕ):ℝ)*nu A B⌋₊ = n) :
    (entry A B R S j n : ℝ) = summand A B R S j := by
  rw [summand,atKnot]
  simp only [entry,e]
  push_cast
  rw [cast_P,cast_P]

theorem cast_finish (h : seriesData A B R S) (e : (q:ℝ)*nu A B = p) (hq : 0 < q)
    (v : ℚ) (hv : (v:ℝ) = ∑ j ∈ Finset.range q, summand A B R S j) :
    (finish R S p q v : ℝ) = star A B R S := by
  rw [formula h e hq]
  by_cases t : R = 1
  · subst R; simp [finish,hv]
  simp [finish,hv,t,show (R:ℝ) ≠ 1 by exact_mod_cast t]

theorem rational_star (h : seriesData A B R S) (g : ¬ Irrational (nu A B)) :
    ∃ t : ℚ, star A B R S = t := by
  obtain ⟨p,q,_,hq,e⟩ := positive_rat h.freq g
  let f (j : ℕ) := entry A B R S j ⌊((j+1:ℕ):ℝ)*nu A B⌋₊
  refine ⟨_,(cast_finish A B R S h e hq (∑ j ∈ Finset.range q, f j) ?_).symm⟩
  rw [Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => cast_entry _ _ _ _ j _ rfl

theorem rational_other :
    otherEnd A R S = ⊤ ∨ ∃ t : ℚ, otherEnd A R S = ↑(t:ℝ) := by
  unfold otherEnd
  split
  · right
    exact ⟨0,by simp⟩
  split
  · right
    exact ⟨1/(1-S),by simp⟩
  exact Or.inl rfl

end Mech
end FeedbackProof
end
