module

public import FeedbackRates.Proofs.RefinedObligation

/-!
# Decidable prime support and equality recognition on smooth inputs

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

variable {X : Type} [Primcodable X] {j z : X → ℕ} {b : X → ℚ} {r : X → Query}

@[fun_prop] theorem c_divides (h : Computable j) (g : Computable z) :
    ComputablePred fun x => j x ∣ z x :=
  (show ComputablePred (fun x => z x % j x = 0) by fun_prop).of_eq
    fun _ => Nat.dvd_iff_mod_eq_zero.symm

@[fun_prop] theorem c_prime (h : Computable j) :
    ComputablePred fun x => (j x).Prime := by
  simp only [Nat.prime_def_lt]
  apply Eff.and (by fun_prop)
  apply all_lt <;> fun_prop

def boundedFactors (K n : ℕ) :=
  ∀ p < n+1, p.Prime → p ∣ n → p ≤ K

def smooth (K : ℕ) (b : ℚ) :=
  boundedFactors K b.num.natAbs ∧ boundedFactors K b.den

def supported (K : ℕ) (q : Query) :=
  smooth K (rat q.1) ∧ smooth K (rat q.2.1) ∧ smooth K (rat q.2.2.1) ∧
    smooth K (rat q.2.2.2)

@[fun_prop] theorem c_factors (h : Computable j) (g : Computable z) :
    ComputablePred fun x => boundedFactors (j x) (z x) := by
  unfold boundedFactors
  apply all_lt <;> fun_prop

@[fun_prop] theorem c_smooth (h : Computable j) (g : Computable b) :
    ComputablePred fun x => smooth (j x) (b x) :=
  Eff.and (c_factors h (reduced_num.comp g)) (c_factors h (reduced_den.comp g))

@[fun_prop] theorem c_supported (h : Computable j) (g : Computable r) :
    ComputablePred fun x => supported (j x) (r x) := by
  unfold supported
  fun_prop

def sources (K : ℕ) (i : Fin K) : ℚ := (i.val:ℚ)+1

theorem sources_pos (K : ℕ) (i : Fin K) : 0 < sources K i := by unfold sources; positivity

def space (K : ℕ) := Submodule.span ℚ (range fun i => log (sources K i))

theorem log_of_bounds (v : 0 < n) (h : boundedFactors K n) : log (n:ℝ) ∈ space K := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases i : n = 1
    · simp [i]
    obtain ⟨p,d,e⟩ := Nat.exists_prime_and_dvd i
    have l := h p (Nat.lt_succ_of_le (Nat.le_of_dvd v e)) d e
    have u := d.one_lt
    have m : log (p:ℝ) ∈ space K := by
      apply Submodule.subset_span
      refine ⟨⟨p-1,by omega⟩,?_⟩
      simp only [sources,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
      congr 1
      exact_mod_cast (by omega : p-1+1=p)
    have r : 0 < n/p := Nat.div_pos (Nat.le_of_dvd v e) d.pos
    have k := Nat.div_lt_self v u
    have w := ih (n/p) k r (fun a y t b => h a (by omega) t (dvd_trans b (Nat.div_dvd_of_dvd e)))
    rw [← Nat.mul_div_cancel' e,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    exact (space K).add_mem m w

theorem log_of_smooth (p : 1 < u) (h : smooth K u) : log u ∈ space K := by
  have v := Rat.num_pos.mpr (zero_lt_one.trans p)
  have r := Rat.den_pos u
  rw [Rat.cast_def,Real.log_div (by positivity) (by positivity)]
  apply (space K).sub_mem _ (log_of_bounds r h.2)
  have l := log_of_bounds (Int.natAbs_pos.mpr v.ne') h.1
  rwa [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (by positivity)] at l

theorem span_of_support (h : queryData q) (k : supported K q) : spanned (sources K) q :=
  ⟨h,log_of_smooth h.1 k.1,log_of_smooth h.2.1 k.2.1,log_of_smooth h.2.2.1 k.2.2.1,
    log_of_smooth h.2.2.2 k.2.2.2⟩

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
