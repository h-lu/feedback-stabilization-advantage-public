module

public import FeedbackRates.Proofs.EndpointReduction
public import FeedbackRates.Proofs.IntervalTest
public import FeedbackRates.Proofs.ExactEntries
public import FeedbackRates.Proofs.DecisionCases

/-!
# Signs of rational affine functions of the two extremal displacements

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

variable {a b r s c d' u v : X → ℝ} {f : X → SeriesInput}

theorem exact_affine (irr : Irrationality) (cf : Computable f)
    (h : ∀ x, D x → seriesPromise (f x)) (cu : Exact u) (cv : Exact v) :
    decides D (fun x => v x + u x * finiteEnd (f x) = 0) := by
  obtain ⟨q,c,e⟩ := cv.neg.div cu
  have g := (compare_all irr cf c h).2
  have l := decides.of_comp (D := D) (cu.eq Exact.zero)
  have m := decides.of_comp (D := D) (cv.eq Exact.zero)
  apply ((l.and m).or (l.not.and g)).iff
  intro x _
  by_cases t : u x = 0
  · simp [t]
  simp only [t,not_false_eq_true,false_and,true_and,false_or,e]
  rw [eq_div_iff t,mul_comm]
  constructor <;> intro <;> linarith

theorem affine_test (irr : Irrationality) (cf : Computable f)
    (h : ∀ x, D x → seriesPromise (f x)) (cu : Exact u) (cv : Exact v) :
    decides D (fun x => v x + u x * finiteEnd (f x) < 0) := by
  have e := exact_affine irr cf h cu cv
  have t := cv.both.add (cu.both.mul (compute.comp cf h))
  exact semi_both (Eff.compare t.2 Both.zero.1)
    (((Eff.compare Both.zero.2 t.1).or e.sides.1).iff fun _ _ =>
      by rw [not_lt,le_iff_lt_or_eq,eq_comm])

theorem exact_far (ca : Exact a) (cr : Exact r) (cs : Exact s) (cv : Exact v) (cu : Exact u) :
    Exact (fun x => far (a x) (r x) (s x) (v x) (u x)) := by
  have e : Exact (fun x => Mech.finite (r x) (s x)) := by
    have t := (Exact.one.div (Exact.one.sub cs)).mul
      (Exact.choose (cr.eq Exact.one) Exact.zero Exact.one)
    simpa only [Mech.finite,knot,Nat.cast_zero,mul_zero,pow_zero,one_div] using t
  exact Exact.choose (Eff.and (cr.lt ca) (cs.lt Exact.one)) (cv.add (cu.mul e)) cu

theorem chart_decision (irr : Irrationality) (ca : Exact a) (cb : Exact b)
    (cr : Exact r) (cs : Exact s) (cc : Exact c) (cd : Exact d') (cu : Exact u) (cv : Exact v)
    (h : ∀ x, D x → seriesData (a x) (b x) (r x) (s x)) :
    decides D (fun x => chartGain (a x) (b x) (r x) (s x) (c x) (d' x) (u x) (v x)) := by
  have g : Exact (fun x => u x * amp (r x) (c x) (d' x)) :=
    cu.mul (Exact.choose (cr.eq Exact.one) cc cd)
  have j := exact_far ca cr cs cv g
  have y := g.mul j
  have z := cv.mul j
  obtain ⟨a',pa,ea⟩ := ca
  obtain ⟨b',pb,eb⟩ := cb
  obtain ⟨r',pr,er⟩ := cr
  obtain ⟨s',ps,es⟩ := cs
  let F (x : X) : SeriesInput := (pack (a' x),pack (b' x),pack (r' x),pack (s' x))
  have k : Computable F := by unfold F; fun_prop
  have w (x) (hx : D x) : seriesPromise (F x) := by
    simpa only [F,seriesPromise,pack_spec,ea,eb,er,es] using h x hx
  apply (affine_test irr k w y z).iff
  intro x hx
  rw [chart_iff (h x hx)]
  simp only [finiteEnd,F,pack_spec,ea,eb,er,es]
  ring_nf

end Endpoint
end FeedbackProof
end
