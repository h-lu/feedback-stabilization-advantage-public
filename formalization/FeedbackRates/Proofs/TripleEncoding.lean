module

public import FeedbackRates.Proofs.TripleGate
public import FeedbackRates.Proofs.SeparatedProcedure

/-!
# Exact rational input records for the order-three logarithm test

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogGate
open Real (log)
open Mech
variable {a b r s x y u v t : ℝ}

open Eff Computable

def cells (a b r s t : ℚ) (i j k : ℕ) : ℚ :=
  if i = 0 then
    if j = k then (if j = 0 then a else if j = 1 then r else 1) else 0
  else if k = 0 then (if j = 0 then 1 else 0)
  else if k = 1 then (if j = 0 then 1/b else if j = 1 then s/b else 0)
  else if j = 0 then -t/b else 1/b

def build (a b r s : ℚ) := record 2 3 (cells a b r s (threshold a b r s))
def encode (q : Query) :=
  build (rat q.1 * rat q.2.2.1) (1/(rat q.2.1 * rat q.2.2.2)) (rat q.2.2.1) (1/rat q.2.2.2)

theorem computed : Computable encode := by
  unfold encode build
  apply crecord (const 2) (const 3)
  unfold cells threshold margin
  simp only [← one_div]
  fun_prop

theorem built (A B R S : ℚ) :
    pairAt 3 (build A B R S) = pair A B R S (threshold (A:ℝ) B R S) := by
  ext i j k
  unfold build
  rw [show ∀ f, pairAt 3 (record 2 3 f) i j k = (f i j k:ℝ) from fun f =>
    congrArg (Rat.cast : ℚ → ℝ) (cell_record f i j k)]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cells,pair,duo,threshold,margin,div_eq_mul_inv]

theorem reduction (q : Query) (z : queryData q) :
    orderThree (encode q) ∧ (strict (encode q) ↔ lessLog q) := by
  have hx : (1:ℝ) < rat q.1 := by exact_mod_cast z.1
  have hy : (1:ℝ) < rat q.2.1 := by exact_mod_cast z.2.1
  have hu : (1:ℝ) < rat q.2.2.1 := by exact_mod_cast z.2.2.1
  have hv : (1:ℝ) < rat q.2.2.2 := by exact_mod_cast z.2.2.2
  have ha := one_lt_mul_of_lt_of_le hx hu.le
  have hb := one_lt_mul_of_lt_of_le hy hv.le
  have e : pairData 3 (encode q) := ⟨rfl,rfl,by simp [encode,build,record]⟩
  rw [orderThree,Locate.strict_pair e,encode,built]
  push_cast
  have p := one_div_pos.mpr (zero_lt_one.trans hb)
  have c := (div_lt_one (zero_lt_one.trans hb)).mpr hb
  have r := zero_lt_one.trans hu
  have s := one_div_pos.mpr (zero_lt_one.trans hv)
  have k := lt_mul_of_one_lt_left r hx
  exact ⟨⟨e,(ordered ha p c r s _).pos⟩,(gain_test ha p c hu k s).trans (ratio_test hx hy hu hv)⟩

theorem reverse_decision (d : decides orderThree strict) : decides queryData lessLog :=
  (d.comp computed (R := queryData) fun q z => (reduction q z).1).iff
    (fun q z => (reduction q z).2)

end LogGate
end FeedbackProof
end
