module

public import FeedbackRates.Proofs.TorusMeasure
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-!
# A necessary Diophantine condition for the logarithmic decision obstruction

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

open LogMatrix
variable {H B : ℝ}

open Eff LogTest

theorem measure.not_liouville (h : measure α) : ¬ Liouville α := by
  obtain ⟨M,m,z⟩ := h
  have t : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨n,e⟩ := exists_nat_gt (M+M/log 2)
  have r := (div_lt_iff₀ t).mp (show M/log 2 < n-M by linarith)
  intro li
  obtain ⟨a,b,k,_,l⟩ := li n
  have p : (2:ℝ) ≤ b := by exact_mod_cast (show (2:ℤ) ≤ b by omega)
  have q := z a b.toNat (by omega)
  have j := congrArg (fun i : ℤ => (i:ℝ)) (Int.toNat_of_nonneg (by omega : 0 ≤ b))
  simp only [Int.cast_natCast] at j
  rw [j] at q
  have i := q.trans l
  have b0 : 0 < (b:ℝ) := by linarith
  rw [one_div,← Real.exp_log (by positivity : 0 < (b:ℝ)^n),Real.log_pow,← Real.exp_neg,
    Real.exp_lt_exp] at i
  have v : 0 ≤ (n:ℝ)-M := by linarith [div_pos m t]
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) p) v]

theorem exceptional (q : Query) (h : queryData q) (e : exceptionAt q) :
    measure (log (rat q.2.2.1) / log (rat q.1)) ∧
    measure (log (rat q.1) / log (rat q.2.1)) := by
  obtain ⟨i,j,_⟩ := necessary q h e
  obtain ⟨x,y,u,v⟩ := h
  have ax := Real.log_pos (by exact_mod_cast x : (1:ℝ) < rat q.1)
  have ay := Real.log_pos (by exact_mod_cast y : (1:ℝ) < rat q.2.1)
  refine both ay.ne' j.irrational i.irrational (rational_log x) (rational_log y) ?_ ?_
  · rw [div_mul_cancel₀ _ ax.ne']
    exact rational_log u
  rw [show log (rat q.2.2.1)/log (rat q.1) = log (rat q.2.2.2)/log (rat q.2.1) from e.1,
    div_mul_cancel₀ _ ay.ne']
  exact rational_log v

theorem exceptional_exclusion (q : Query) (h : queryData q) (e : exceptionAt q) :
    ¬ Liouville (log (rat q.2.2.1) / log (rat q.1)) ∧
    ¬ Liouville (log (rat q.1) / log (rat q.2.1)) :=
  ⟨(exceptional q h e).1.not_liouville,(exceptional q h e).2.not_liouville⟩

end Torus
end FeedbackProof
end
