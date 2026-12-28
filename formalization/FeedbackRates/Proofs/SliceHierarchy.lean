module

public import FeedbackRates.Proofs.RateHierarchy

/-!
# Totality reductions on a single integer entry and on every enclosing promise

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hierarchy
open Eff Computable LinearTest
variable {X : Type} [Primcodable X] {D P S : X → Prop}

def exactTotal (J : Slice m d) := ∀ e, total e ↔ L (J.B e) = 1

theorem by_total {D : Input → Prop} (v : ∀ z, D z → valid z) {f : ℕ → Input}
    (c : Computable f) (h : ∀ e, D (f e) ∧ (total e ↔ equal (f e))) :
    classifications D := by
  have a := hard_by total_hard c h
  have b : hard sigmaTwo D strict := by
    intro S p
    obtain ⟨g,c,d⟩ := a (fun e => ¬S e) p
    refine ⟨g,c,fun e => ⟨(d e).1,?_⟩⟩
    exact not_iff_not.mp ((d e).2.trans (not_strict (v _ (d e).1)).symm)
  refine ⟨⟨⟨_,pi_equal,fun z p => and_iff_right (v _ p)⟩,a⟩,
    ⟨⟨_,sigma_strict,fun z p => and_iff_right (v _ p)⟩,b⟩,?_,?_⟩
  · obtain ⟨_,c,h⟩ := a _ (pi_of_re re_halt)
    exact fun d => no_complement (recovers c h d).2
  have p : sigmaTwo (fun e => ¬halt e) := by simpa [sigmaTwo] using pi_of_re re_halt
  obtain ⟨_,c,h⟩ := b _ p
  exact fun d => no_complement (recovers c h d).1

variable {J : Slice m d}

theorem classification (h : exactTotal J) {D : Input → Prop}
    (sub : ∀ z, integerOne m d z → D z) (v : ∀ z, D z → valid z) : classifications D := by
  obtain ⟨f,c,r⟩ := J.records
  apply by_total v c
  intro e
  refine ⟨sub _ (J.integer_one (r _)),?_⟩
  rw [h e,equal,(same_rates (r e)).1,(same_rates (r e)).2,J.feedback,eq_comm]

theorem on_integer (h : exactTotal J) : oneSlotHierarchy m d := by
  obtain ⟨f,c,r⟩ := J.records
  have a (e) : total e ↔ equal (f e) := by
    rw [h e,equal,(same_rates (r e)).1,(same_rates (r e)).2,J.feedback,eq_comm]
  refine ⟨classification h (fun _ => id) (fun _ h => h.1.1),
    J.A,J.u,J.entries,fun _ => J.uniform _,?_,f,J.code,c,J.ccode,
    fun e => ⟨by rw [J.int_eq]; exact r e,J.integer_one (r e),a e,?_⟩⟩
  · exact by_total (fun _ ⟨_,p⟩ => p.1) c (fun e => ⟨J.on_slice (r e),a e⟩)
  rw [a,← not_strict (r e).1,not_not]

theorem actual_size (h : exactTotal J) : oneSlotHierarchy m d ∧ classifications (shape m d) ∧
    classifications (fun z => shape m d z ∧ F (read z) = 1) :=
  ⟨on_integer h,classification h (fun _ h => h.1) (fun _ h => h.1),
    classification h (fun _ h => ⟨h.1,h.2.2⟩) (fun _ h => h.1.1)⟩

theorem generators {K : Hist.Kit k} (a : K.represents Hist.accepts) :
    exactTotal K.slice ∧ exactTotal K.binary := by
  constructor
  · intro e; rw [K.given]; exact K.total_iff a e
  intro e
  exact (K.total_iff a e).trans (K.lower e).2

end Hierarchy
open Hierarchy

theorem prove_rationalHierarchy :
  classifications valid ∧ classifications (fun z => valid z ∧ F (read z) = 1) ∧
    piTwo (fun z => valid z ∧ equal z) ∧ sigmaTwo (fun z => valid z ∧ strict z) := by
  obtain ⟨_,K,h⟩ := Hist.prefix_kit
  have a := (generators h).1
  exact ⟨classification a (fun _ h => h.1.1) (fun _ => id),
    classification a (fun _ h => ⟨h.1.1,h.2.2⟩) (fun _ h => h.1),pi_equal,sigma_strict⟩

end FeedbackProof
end
