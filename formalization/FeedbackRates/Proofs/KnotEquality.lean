module

public import FeedbackRates.Proofs.KnotApprox

/-!
# Exact comparison on periodic series and reduction of the remaining equality test

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Endpoint
open Real (log exp)
open Mech Eff Computable
variable {X : Type} [Primcodable X] {D : X → Prop}

def matchValue (x : SeriesInput) (y : ℚ) :=
  ∃ p q : ℕ, 0 < q ∧ A x^p * B x^q = 1 ∧ finish (R x) (S x) p q (part x q) = y

@[fun_prop] theorem cfinish {f g h : X → ℚ} {n k : X → ℕ}
    (hf : Computable f) (hg : Computable g) (hn : Computable n) (hk : Computable k)
    (hh : Computable h) :
    Computable fun x => finish (f x) (g x) (n x) (k x) (h x) := by
  have w : Computable (fun x => if f x = 1 then (n x : ℚ) else 0) :=
    choose (by fun_prop) (qNat hn) (const 0)
  unfold finish
  fun_prop

theorem semi_match {f : X → SeriesInput} {g : X → ℚ} (hf : Computable f) (hg : Computable g) :
    Semi D (fun x => matchValue (f x) (g x)) := by
  apply semi_exists
  apply semi_exists
  apply semi_of_comp
  apply Eff.and
  · fun_prop
  apply Eff.and <;> fun_prop

theorem match_iff {x : SeriesInput} (hx : seriesPromise x) (y : ℚ) :
    matchValue x y ↔ ¬ Irrational (freq x) ∧ finiteEnd x = y := by
  have h := data hx
  constructor
  · rintro ⟨p,q,hq,pow,rfl⟩
    have c := (balance_iff h p q).mpr (by exact_mod_cast pow)
    exact ⟨negative_irr hq c,(cast_finish _ _ _ _ h c hq _ (part_eq hx q)).symm⟩
  rintro ⟨g,t⟩
  obtain ⟨p,q,_,hq,e⟩ := positive_rat h.freq g
  refine ⟨p,q,hq,?_,Rat.cast_injective (α := ℝ)
    ((cast_finish _ _ _ _ h e hq _ (part_eq hx q)).trans t)⟩
  exact_mod_cast (balance_iff h p q).mp e

theorem equality_on {f : X → SeriesInput} {g : X → ℚ} (hf : Computable f) (hg : Computable g)
    (h : ∀ x, D x → seriesPromise (f x))
    (e : ∀ x, D x → finiteEnd (f x) = g x → ¬ Irrational (freq (f x))) :
    Semi D fun x => finiteEnd (f x) = g x :=
  (semi_match (D := D) hf hg).iff fun x hx =>
    (match_iff (h x hx) _).trans ⟨And.right,fun t => ⟨e x hx t,t⟩⟩

theorem decide_compare {f : X → SeriesInput} {g : X → ℚ} (hf : Computable f) (hg : Computable g)
    (h : ∀ x, D x → seriesPromise (f x))
    (e : ∀ x, D x → finiteEnd (f x) = g x → ¬ Irrational (freq (f x))) :
    (decides D fun x => finiteEnd (f x) < g x) ∧
    (decides D fun x => finiteEnd (f x) = g x) := by
  have s := compute.2.atQ hf h hg
  have t := compute.1.atQ hf h hg
  have u := equality_on hf hg h e
  exact ⟨semi_both s ((u.or t).iff fun _ _ => by rw [not_lt,le_iff_eq_or_lt,eq_comm]),
    semi_both u ((s.or t).iff fun _ _ => ne_iff_lt_or_gt.symm)⟩

theorem periodic_compare :
    let D := fun x : SeriesInput × ℕ => seriesPromise x.1 ∧ ¬ Irrational (freq x.1)
    (decides D fun x => finiteEnd x.1 < rat x.2) ∧
    (decides D fun x => finiteEnd x.1 = rat x.2) := by
  intro D
  exact decide_compare fst (comp_rat.comp snd) (fun _ h => h.1) (fun _ h _ => h.2)

/-- The sole extra input to the comparison algorithm, stated for every rational chart. -/
def Irrationality :=
  ∀ a b r s : ℚ, seriesData a b r s → Irrational (nu a b) → Irrational (star a b r s)

theorem compare_all (irr : Irrationality) {f : X → SeriesInput} {g : X → ℚ}
    (hf : Computable f) (hg : Computable g) (h : ∀ x, D x → seriesPromise (f x)) :
    (decides D fun x => finiteEnd (f x) < g x) ∧
    (decides D fun x => finiteEnd (f x) = g x) :=
  decide_compare hf hg h fun _ hx he k => irr _ _ _ _ (data (h _ hx)) k ⟨_,he.symm⟩

end Endpoint
end FeedbackProof
end
