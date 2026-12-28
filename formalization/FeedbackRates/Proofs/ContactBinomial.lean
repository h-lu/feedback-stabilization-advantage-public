module

public import FeedbackRates.Proofs.ContactFamilies
public import FeedbackRates.Proofs.ClusterLower

/-!
# Integral polynomials and their expansion on a disk in the direction parameter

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


def polynomial (w : ι → Cell) (a : ι → ℤ) (u j : ℕ) : ℤ[X] := action (ruler w u j) a

theorem degree_le (w : ι → Cell) (a : ι → ℤ) (u j : ℕ) :
    (polynomial w a u j).natDegree ≤ j :=
  action.degree a fun _ => formPoly.degree _ _ _

theorem eval_real (w : ι → Cell) (a : ι → ℤ) (u j : ℕ) (x : ℝ) :
    aeval x (polynomial w a u j) = ∑ i, (a i:ℝ) * linear (w i) x u ^ j := by
  simp only [polynomial,action.read,ruler.at]

def mixed (w : ι → Cell) (a : ι → ℤ) (u j r : ℕ) (α : ℝ) :=
  ∑ i, (a i:ℝ) * along (w i) u ^ r * linear (w i) α u ^ (j-r)

theorem eval_complex (w : ι → Cell) (a : ι → ℤ) (u j : ℕ) (α : ℝ) (z : ℂ) :
    (overC (polynomial w a u j)).eval z =
      ∑ r ∈ Finset.range (j+1), (mixed w a u j r α : ℂ) * (z-α)^r * (j.choose r:ℂ) := by
  rw [overC,eval_map,← aeval_def,polynomial,action]
  simp only [mixed,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_intCast,
    Finset.sum_mul,map_sum,map_mul,eq_intCast,map_intCast]
  rw [Finset.sum_comm (s:=Finset.range (j+1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have b : aeval z (ruler w u j i) =
      ((along (w i) u : ℂ)*(z-α) + (linear (w i) α u:ℂ))^j := by
    simp only [ruler,formPoly,map_pow,map_add,map_mul,aeval_X,map_intCast,
      eq_intCast,along,linear]
    push_cast
    congr 1
    ring
  rw [b,add_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_pow]
  ring

end Contact
end LogMatrix.Patch
end FeedbackProof
end
