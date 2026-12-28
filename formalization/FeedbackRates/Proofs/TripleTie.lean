module

public import FeedbackRates.Proofs.TripleComparison
public import FeedbackRates.Proofs.LineProcedure

/-!
# Recognizing a possible triple tie by a single logarithmic comparison

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Three
open Eff Computable
open Real (log)
variable {X : Type} [Primcodable X] {H : X → Prop} {T : X → Family 2 3}

theorem Ordered.arithmetic {A : Family 2 3} (z : Ordered A) :
    0 < LogTest.lhs (top A) (1/bot A) (1/mid₀ A) (1/mid₁ A) ↔ low A := by
  rw [LogTest.lhs,low,Mech.middle_lt z.pr z.ps,nu,one_div (mid₀ A),one_div (mid₁ A),
    Real.log_inv,Real.log_inv]
  conv => rhs; rw [← mul_lt_mul_iff_right₀ (Real.log_pos z.a1),mul_zero,mul_add,← mul_assoc,mul_div_cancel₀ _ (Real.log_pos z.a1).ne']
  constructor <;> intro <;> nlinarith

theorem ExactTriple.low_test (c : ExactTriple T) (d : decides queryData lessLog)
    (o : ∀ x, H x → Ordered (T x)) : decides H fun x => low (T x) := by
  obtain ⟨a,ca,ea⟩ := c.norm 0 0 0
  obtain ⟨b,cb,eb⟩ := Exact.one.div (c.norm 1 0 0)
  obtain ⟨r,cr,er⟩ := Exact.one.div (c.norm 0 1 1)
  obtain ⟨s,cs,es⟩ := Exact.one.div (c.norm 1 1 1)
  have h (x) (hx : H x) := LogTest.make_ok
    (show 1 < (a x:ℝ) by rw [ea]; exact (o x hx).a1)
    (show 1 < (b x:ℝ) by rw [eb]; exact (one_lt_div (o x hx).pb).mpr (o x hx).b1)
    (show 0 < (r x:ℝ) by rw [er]; exact one_div_pos.mpr (o x hx).pr)
    (show 0 < (s x:ℝ) by rw [es]; exact one_div_pos.mpr (o x hx).ps)
  apply (d.comp (R := H) (LogTest.make_comp ca cb cr cs) (fun x hx => (h x hx).1)).iff
  intro x hx
  rw [(h x hx).2,ea,eb,er,es]
  exact (o x hx).arithmetic

theorem ExactTriple.with_ties (c : ExactTriple T) (irr : Endpoint.Irrationality)
    (d : decides queryData lessLog) (h : ∀ x, H x → positiveTri (T x)) :
    decides H fun x => gain (T x) := by
  apply c.orientations h
  intro σ
  let G := fun x => H x ∧ crossing (exterior (T x ∘ σ))
  have z (x) (hx : G x) : Ordered (T x ∘ σ) := ⟨perm_positive (h x hx.1) σ,hx.2⟩
  have t := c.perm σ
  have u := t.low_test d z
  have k := u.guarded (t.ready_test irr fun x hx =>
    ⟨z x hx.1,(z x hx.1).criterion.mp hx.2⟩)
  exact k.iff fun x hx => ⟨And.right,fun l =>
    ⟨(z x hx).criterion.mpr (ends (z x hx).pos l),l⟩⟩

end Three
end FeedbackProof
end
