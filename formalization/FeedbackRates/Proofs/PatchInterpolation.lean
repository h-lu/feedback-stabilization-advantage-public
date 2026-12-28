module

public import FeedbackRates.Proofs.ExpApprox

/-!
# A finite grid of moments for a rank-one logarithm table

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

open Polynomial

theorem interpolate {a b : ι → ℝ} {j : ℕ} (jk : j < K)
    (h : ∀ u : Fin K, ∑ i, c i * (a i + b i * u.val) ^ j = 0)
    (x : ℝ) : ∑ i, c i * (a i + b i * x) ^ j = 0 := by
  let P : ℝ[X] := ∑ i, C (c i) * (C (a i) + C (b i) * X)^j
  have d : P.natDegree ≤ j := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    refine natDegree_pow_le.trans ?_
    apply mul_le_of_le_one_right (Nat.zero_le _)
    exact natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp))
  have e (z : ℝ) : P.eval z = ∑ i, c i * (a i + b i*z)^j := by
    simp [P,eval_finsetSum]
  have y : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f:=fun u : Fin K => (u.val:ℝ)) ?_ ?_ (by simpa using d.trans_lt jk)
    · intro r s v
      exact Fin.ext (Nat.cast_injective (R:=ℝ) v)
    · intro u
      rw [e,h]
  rw [← e,y,eval_zero]

abbrev Cell := Fin 4 → ℕ

def linear (a : Cell) (x y : ℝ) : ℝ :=
  a 0 + a 1 * x + (a 2 + a 3 * x)*y

def moments (w : ι → Cell) (c : ι → ℝ) (K : ℕ) : Prop :=
  ∀ j x y : Fin K, ∑ i, c i * linear (w i) x.val y.val ^ j.val = 0

variable {w : ι → Cell}

theorem moments.real (h : moments w c K) {j : ℕ} (jk : j < K) (x y : ℝ) :
    ∑ i, c i * linear (w i) x y ^ j = 0 := by
  apply interpolate (a:=fun i => (w i 0:ℝ) + w i 1 * x)
    (b:=fun i => (w i 2:ℝ) + w i 3 * x) jk _ y
  intro v
  have r (z : ℝ) (i : ι) : (w i 0:ℝ) + w i 1 * z +
      (w i 2 + w i 3 * z) * v.val =
      w i 0 + w i 2 * v.val + (w i 1 + (w i 3:ℝ)*v.val) * z := by ring
  simp_rw [r]
  refine interpolate jk ?_ x
  intro u
  have t := h ⟨j,jk⟩ u v
  unfold linear at t
  simpa only [r] using t

end LogMatrix.Patch
end FeedbackProof
end
