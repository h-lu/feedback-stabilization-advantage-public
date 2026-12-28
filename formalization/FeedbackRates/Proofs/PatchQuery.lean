module

public import FeedbackRates.Proofs.PatchPropagation

/-!
# Simultaneous rational tests forced by any missed logarithmic coincidence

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

def bases (q : Query) : Fin 4 → ℚ :=
  ![rat q.1,rat q.2.2.1,rat q.2.1,rat q.2.2.2]

def table (q : Query) (i : Fin 4) := log (bases q i)

theorem query_pos {q : Query} (h : queryData q) (i : Fin 4) : 1 < bases q i := by
  fin_cases i
  exact h.1
  exact h.2.2.1
  exact h.2.1
  exact h.2.2.2

theorem query_propagation (q : Query) (h : queryData q) (e : exceptionAt q) :
    propagation (table q) := by
  have p (i : Fin 4) : 0 < table q i := Real.log_pos (by exact_mod_cast query_pos h i)
  have r : table q 1 / table q 0 = table q 3 / table q 2 := e.1
  refine cone.propagation ?_ (p 0).ne' (fun i => rational_log (query_pos h i))
    (exception_polynomial q h e).1
  rw [cone,mul_comm]
  exact ((div_eq_div_iff (p 0).ne' (p 2).ne').mp r).symm

def power (q : Query) (a : Cell) : ℚ :=
  ∏ i, bases q i ^ a i

theorem table.eval {q : Query} (h : queryData q) (a : Cell) :
    exp (coordinate (table q) a) = (power q a:ℝ) := by
  rw [coordinate_sum,Real.exp_sum,power,Rat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have p : 0 < (bases q i:ℝ) := zero_lt_one.trans (by exact_mod_cast query_pos h i)
  rw [Real.exp_nat_mul,table,Real.exp_log p,Rat.cast_pow]

def tests (q : Query) (w : ι → Cell) (c : ι → ℝ) (R : ℕ) : Prop :=
  moments w (fun i => c i * power q (w i)) R

theorem necessary_tests (q : Query) (h : queryData q) (e : exceptionAt q) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Cube n → ℝ, valid n c → tests q (sites n) c R := by
  filter_upwards [query_propagation q h e R] with n y c r
  have g : shift (sites n) c (table q) = fun i => c i * power q (sites n i) := by
    funext i
    rw [shift,table.eval h]
  rw [tests,← g]
  exact y c r

end LogMatrix.Patch
end FeedbackProof
end
