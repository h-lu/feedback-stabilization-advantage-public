module

public import FeedbackRates.Proofs.PowerTranscendence
public import FeedbackRates.Proofs.FixedComparison

/-!
# Obstruction in logarithmic dimension at most two

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

open Polynomial Eff LogTest

theorem quadratic (h : Transcendental ℚ α) {s t r : ℚ}
    (k : (s:ℝ)*α^2 + t*α + r = 0) : s = 0 := by
  have p := transcendental_iff.mp h (C s * Polynomial.X^2 + C t * Polynomial.X + C r) (by
    simpa using k)
  have q := congrArg (fun p : Polynomial ℚ => p.coeff 2) p
  simpa [coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C] using q

theorem triple_span (k : x ≠ 0) (h : Irrational (a/x))
    (d : ¬LinearIndependent ℚ ![y,a,x]) : ∃ s t : ℚ, y = s*a + t*x := by
  have l : y ∈ Submodule.span ℚ (range ![a,x]) := by
    by_contra r
    exact d ((logs_indep k h).finCons r)
  rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union,
    Submodule.mem_span_pair] at l
  obtain ⟨s,t,p⟩ := l
  exact ⟨s,t,by simpa only [Rat.smul_def] using p.symm⟩

theorem independent (k : x ≠ 0) (l : y ≠ 0) (h : Irrational (a/x))
    (g : Transcendental ℚ (a/x)) (e : a/x = b/y) (r : Irrational (x/y)) :
    LinearIndependent ℚ ![y,a,x] ∨ LinearIndependent ℚ ![b,a,x] := by
  by_contra! z
  obtain ⟨s,t,u⟩ := triple_span k h z.1
  obtain ⟨p,q,v⟩ := triple_span k h z.2
  have d : s = 0 := by
    apply quadratic (t := t-p) (r := -q) g
    rw [div_eq_div_iff k l,u,v] at e
    push_cast
    field_simp
    linarith
  have j := r.inv
  rw [inv_div] at j
  apply j
  refine ⟨t,?_⟩
  rw [u,d,Rat.cast_zero,zero_mul,zero_add,mul_div_cancel_right₀ _ k]

def large (q : Query) :=
  LinearIndependent ℚ ![log (rat q.2.1),log (rat q.2.2.1),log (rat q.1)] ∨
  LinearIndependent ℚ ![log (rat q.2.2.2),log (rat q.2.2.1),log (rat q.1)]

theorem necessary (q : Query) (h : queryData q) (e : exceptionAt q) :
    Transcendental ℚ (log (rat q.2.2.1) / log (rat q.1)) ∧
    Transcendental ℚ (log (rat q.1) / log (rat q.2.1)) ∧ large q := by
  obtain ⟨x,y,u,v⟩ := h
  obtain ⟨p,t⟩ := e
  rw [coincident] at p
  rw [test,sync_iff u x v y,sync_iff x y u v,alternate x y v,p] at t
  have i : Irrational (log (rat q.2.2.1) / log (rat q.1)) := by
    rw [p]
    exact not_not.mp fun n => t (.inl ⟨rfl,n⟩)
  have j : Irrational (log (rat q.1) / log (rat q.2.1)) :=
    not_not.mp fun n => t (.inr ⟨rfl,n⟩)
  have r := log_ratio x u i
  exact ⟨r,log_ratio y x j,independent
    (Real.log_pos (by exact_mod_cast x : (1:ℝ) < rat q.1)).ne'
    (Real.log_pos (by exact_mod_cast y : (1:ℝ) < rat q.2.1)).ne' i r p j⟩

def restricted (q : Query) := queryData q ∧ ¬ large q

theorem small_decide :
    decides restricted coincident ∧ decides restricted lessLog := by
  have e : decides restricted coincident := (decides.of_comp ctest).iff fun q h =>
    ⟨sound q h.1,fun p => not_not.mp fun n => h.2 (necessary q h.1 ⟨p,n⟩).2.2⟩
  have l : Semi restricted lessLog := query_cuts.1.congr (fun _ h => h.1) fun _ _ => Iff.rfl
  have r : Semi restricted (fun q => ¬lessLog q ∧ ¬coincident q) :=
    query_cuts.2.congr (fun _ h => h.1) fun _ _ => Iff.rfl
  exact ⟨e,semi_both l ((r.or e.sides.1).iff fun _ _ =>
    ⟨fun h => h.elim And.left Eq.not_lt,
      fun h => or_iff_not_imp_right.mpr (And.intro h)⟩)⟩

end LogMatrix
end FeedbackProof
end
