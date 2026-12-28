module

public import FeedbackRates.Proofs.RefinedSmooth

/-!
# Effective witnesses outside any prescribed prime support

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
variable {f : ℕ × Query → ℕ}

def scale (f : ℕ × Query → ℕ) (K : ℕ) (q : Query) := max (amount q) (f (K,q))

def missed (f : ℕ × Query → ℕ) (K : ℕ) (q : Query) :=
  queryData q ∧ ¬supported K q ∧ ¬coincident q ∧
    |discrepancy q| < (threshold (scale f K q):ℝ)

theorem escape (w : ¬gapProcedure) (c : Computable f) (K : ℕ) : ∃ q, missed f K q := by
  by_contra z
  have s : Computable (scale f K) := natMax c_amount (c.comp ((const K).pair Computable.id))
  have t := (semi_of_comp (c_supported (Computable.const K) (Computable.id (α:=Query)))).and
    (certify (sources K) (R:=queryData))
  have a := (semi_of_comp (c_supported (Computable.const K) (Computable.id (α:=Query))).not).and
    (sw (c_threshold.comp s))
  refine w (comparison.mpr (residual_iff.mpr ((t.or a).iff ?_)))
  intro q h
  rw [matching (sources_pos K) h]
  constructor
  · rintro (⟨_,_,j⟩ | ⟨y,l⟩)
    · exact j
    exact by_contra fun m => z ⟨q,h,y,m,l⟩
  intro i
  by_cases k : supported K q
  · exact Or.inl ⟨k,span_of_support h k,i⟩
  refine Or.inr ⟨k,?_⟩
  rw [discrepancy_zero.mpr i,abs_zero]
  exact_mod_cast threshold_pos ((small_number q).trans (le_max_left _ _))

theorem possible_failure (c : Computable f) : REPred (fun x : ℕ × Query => missed f x.1 x.2) := by
  have d : Semi queryData (fun q => ¬coincident q) :=
    (query_cuts.1.or query_cuts.2).iff fun _ _ => ⟨fun r => r.elim LT.lt.ne And.right,
      fun k => or_iff_not_imp_left.mpr fun i => ⟨i,k⟩⟩
  let D (x : ℕ × Query) := queryData x.2
  have h : Semi D (fun x => ¬supported x.1 x.2) :=
    semi_of_comp (c_supported Computable.fst Computable.snd).not
  have g : Semi D (fun x => |discrepancy x.2| < (threshold (scale f x.1 x.2):ℝ)) :=
    cuts.abs.2.atQ Computable.snd (fun _ => id)
      (c_threshold.comp (natMax (c_amount.comp Computable.snd) c))
  obtain ⟨_,u,e⟩ := h.and ((d.comp Computable.snd (fun _ => id)).and g)
  exact (re_inter (pull query_comp (Computable.snd (α:=ℕ))).to_re u).of_eq
    fun x => and_congr_right fun k => e x k

theorem re_select {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
    {P : X × Y → Prop} (c : REPred P) (u : ∀ x, ∃ y, P (x,y)) :
    ∃ r : X → Y, Computable r ∧ ∀ x, P (x,r x) := by
  let g (n : ℕ) := (Encodable.decode (α:=Y) n).getD default
  have e : Computable g := Eff.getD Primrec.decode.to_comp (Computable.const _)
  have y : REPred (fun x : X × ℕ => P (x.1,g x.2)) :=
    re_pull c (Computable.fst.pair (e.comp Computable.snd))
  obtain ⟨a,k,h,d⟩ := search y
  have t (x : X) : (a x).Dom := by
    rw [h]
    obtain ⟨q,p⟩ := u x
    refine ⟨Encodable.encode q,?_⟩
    change P (x,g (Encodable.encode q))
    simpa only [g,Encodable.encodek,Option.getD_some] using p
  have m : Computable (fun x => (a x).get (t x)) := k.of_eq_tot fun x => Part.get_mem (t x)
  exact ⟨_,e.comp m, fun x => d x _ (Part.get_mem (t x))⟩

theorem select_witness (w : ¬gapProcedure) (c : Computable f) :
    ∃ r : ℕ → Query, Computable r ∧ ∀ K, missed f K (r K) :=
  re_select (possible_failure c) (escape w c)

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
