module

public import FeedbackRates.Proofs.SixRational

/-!
# Two generating pairs suffice on each fixed irrational line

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

def onLine (α : ℝ) (X U : ℚ) := 1 < X ∧ 1 < U ∧ log U = α*log X

theorem logs_indep (s : y ≠ 0) (t : Irrational (x/y)) :
    LinearIndependent ℚ ![x,y] := by
  rw [linearIndependent_fin2]
  refine ⟨s,fun q k => t ⟨q,?_⟩⟩
  change q • y = x at k
  rw [Rat.smul_def] at k
  exact ((div_eq_iff s).mpr k.symm).symm

theorem triple (h : Irrational α)
    (e : onLine α X U) (f : onLine α Y V) (g : onLine α Z W) :
    ¬ LinearIndependent ℚ ![log Z,log X,log Y] := by
  intro k
  apply six (logs_indep (x := α) (y := 1) one_ne_zero (by simpa)) k
  have w (d : ℚ) (t : 1 < d) : rationalExp (log d) :=
    ⟨d,Real.exp_log (by exact_mod_cast zero_lt_one.trans t)⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [← e.2.2,← f.2.2,← g.2.2]
  · exact w _ g.2.1
  · exact w _ e.2.1
  · exact w _ f.2.1
  · exact w _ g.1
  · exact w _ e.1
  exact w _ f.1

theorem span (h : Irrational α) (e : onLine α X U) (f : onLine α Y V)
    (l : Irrational (log X / log Y)) (g : onLine α Z W) :
    ∃ a b : ℚ, log Z = a*log X + b*log Y := by
  have ind := logs_indep (Real.log_pos (show (1:ℝ) < Y by exact_mod_cast f.1)).ne' l
  have m : log Z ∈ Submodule.span ℚ (range ![log X,log Y]) := by
    by_contra k
    exact triple h e f g (ind.finCons k)
  rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union,
    Submodule.mem_span_pair] at m
  obtain ⟨a,b,t⟩ := m
  exact ⟨a,b,by simpa only [Rat.smul_def] using t.symm⟩

theorem generators (h : Irrational α) (e : onLine α X U) :
    ∃ Y V, onLine α Y V ∧
    ∀ Z W, onLine α Z W → ∃ a b : ℚ, log Z = a*log X + b*log Y := by
  by_cases t : ∃ Y V, onLine α Y V ∧ Irrational (log X / log Y)
  · obtain ⟨Y,V,f,l⟩ := t
    exact ⟨Y,V,f,fun _ _ g => span h e f l g⟩
  refine ⟨X,U,e,fun Z W g => ?_⟩
  have k : ¬Irrational (log X / log Z) := fun m => t ⟨Z,W,g,m⟩
  obtain ⟨q,d⟩ := not_not.mp k
  refine ⟨q⁻¹,0,?_⟩
  have a := (Real.log_pos (show (1:ℝ) < X by exact_mod_cast e.1)).ne'
  rw [Rat.cast_zero,zero_mul,add_zero,Rat.cast_inv,d,inv_div,div_mul_cancel₀ _ a]

end LogMatrix
end FeedbackProof
end
