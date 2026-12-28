module

public import FeedbackRates.Proofs.ContactInteger

/-!
# A necessary rational test and a logarithmic-scale window for the remaining branch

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


open LogTest
variable {q : Query}

theorem consequence (h : queryData q) (e : exceptionAt q) :
    ∃ᶠ n in atTop, (∃ d, admissible n d) ∧ measured q n (order n) (thin n) ∧
      ¬ measured q n (3*side n) (side n) := by
  have p (i : Fin 4) : 0 < table q i := Real.log_pos (by exact_mod_cast query_pos h i)
  have r : table q 1 / table q 0 = table q 3 / table q 2 := e.1
  have y : cone (table q) := by
    rw [cone,mul_comm]
    exact ((div_eq_div_iff (p 0).ne' (p 2).ne').mp r).symm
  obtain ⟨B,b⟩ := cost.exists_bound (t:=table q) (fun i => rational_log (query_pos h i))
  have z := unbounded b (p 0).ne' y (necessary q h e).1
  apply z.mp
  filter_upwards [eventually_ge_atTop 61441] with n g a
  obtain ⟨d,v⟩ := integral g
  exact ⟨⟨d,v⟩,fun _ u => (computational h).mpr (a _ u.real),fun k => rejected h v (k d v)⟩

theorem logarithmic (h : 1 ≤ n) :
    (n:ℝ)/2 ≤ log (side n) ∧ log (side n) ≤ 10*n ∧
    side n = n^6 * order n ∧ side n = n^7 * thin n := by
  have a : (n:ℝ)/2 ≤ log (side n) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (levels h).2.2.2.2)]
    have b : exp ((n:ℝ)/2) ≤ 2^n := by
      have e : exp (1/2) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
      rw [div_eq_mul_one_div,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le e _
    apply b.trans
    have d : 2^n ≤ thin n := Nat.le_mul_of_pos_left _ (by positivity : 0 < n^2)
    exact_mod_cast d.trans ((levels h).2.1.trans (levels h).2.2.1)
  have z := (Real.log_le_iff_le_exp (by exact_mod_cast (levels h).2.2.2.2)).mpr (raised h).1
  exact ⟨a,z,by unfold side order; ring,rfl⟩

def separation :=
  ∀ q : Query, queryData q → ¬test q → ∀ᶠ n in atTop, ¬ measured q n (order n) (thin n)

theorem sufficient (s : separation) : Rigidity := by
  rw [rigidity_iff]
  intro q h e
  obtain ⟨_,v,y⟩ := ((consequence h e).and_eventually (s q h e.2)).exists
  exact y v.2.1

end Contact
end LogMatrix.Patch
end FeedbackProof
end
