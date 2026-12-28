module

public import FeedbackRates.Proofs.RefinedPromise

/-!
# Effective search for an input-dependent precision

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

namespace Divided
variable {p G D : ℕ}

namespace Refined
open Real (sqrt)
variable {C : ℕ}

open Eff Computable LogTest
variable {q : Query} {u : ℚ}
variable {budgetFn : Query → ℕ} {l : Query → ℚ}

theorem query_comp : ComputablePred queryData := by unfold queryData; fun_prop

theorem threshold_bound (v : 0 < C) : (threshold C:ℝ) ≤ 1/C := by
  rw [threshold,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

theorem need {x : ℝ} (v : 0 < x) (n : ℕ) :
    ∃ k : ℕ, n ≤ k ∧ (threshold k:ℝ) < x := by
  obtain ⟨i,l⟩ := exists_nat_one_div_lt v
  refine ⟨n+(i+1),by omega,(threshold_bound (by omega)).trans_lt (lt_of_le_of_lt ?_ l)⟩
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (by omega : i+1 ≤ n+(i+1))

def separatesAt (q : Query) (k : ℕ) :=
  amount q ≤ k ∧ (coincident q ∨ (threshold k:ℝ) < |discrepancy q|)

theorem can_separate (q : Query) : ∃ k, separatesAt q k := by
  by_cases e : coincident q
  · exact ⟨_,le_rfl,Or.inl e⟩
  obtain ⟨k,z,v⟩ := need (abs_pos.mpr (mt discrepancy_zero.mp e)) (amount q)
  exact ⟨_,z,Or.inr v⟩

theorem semi_precision (v : Semi queryData coincident) :
    Semi (fun x : Query × ℕ => queryData x.1) (fun x => separatesAt x.1 x.2) :=
  (semi_of_comp (show ComputablePred fun x : Query × ℕ => amount x.1 ≤ x.2 by fun_prop)).and
    ((v.comp Computable.fst (fun _ => id)).or
      (cuts.abs.1.atQ Computable.fst (fun _ => id) (c_threshold.comp Computable.snd)))

theorem precision (v : Semi queryData coincident) :
    ∃ f : Query → ℕ, Computable f ∧ ∀ q, queryData q → separatesAt q (f q) := by
  obtain ⟨p,h,e⟩ := semi_precision v
  have g := re_union h (re_pull query_comp.not.to_re
    (Computable.fst : Computable (Prod.fst : Query × ℕ → Query)))
  obtain ⟨a,c,d,y⟩ := search g
  have t (q : Query) : (a q).Dom := by
    rw [d]
    by_cases u : queryData q
    · obtain ⟨k,j⟩ := can_separate q
      exact ⟨k,Or.inl ((e (q,k) u).mpr j)⟩
    exact ⟨0,Or.inr u⟩
  refine ⟨fun q => (a q).get (t q),c.of_eq_tot (fun q => Part.get_mem (t q)),fun q hq => ?_⟩
  exact (e (q,(a q).get (t q)) hq).mp ((y q ((a q).get (t q)) (Part.get_mem (t q))).resolve_right (not_not.mpr hq))

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
