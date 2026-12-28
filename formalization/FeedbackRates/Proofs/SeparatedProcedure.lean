module

public import FeedbackRates.Proofs.CriticalSearch
public import FeedbackRates.Proofs.TripleComparison

/-!
# The separated order-three procedure uses no four exponentials input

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

open Locate

theorem active_ends {z : Input} (h : pairData 3 z) :
    active z 0 2 ↔ critical (pairAt 3 z) 0 2 := by
  rcases z with ⟨m,n,w⟩
  simp only [pairData] at h
  obtain ⟨_,rfl,_⟩ := h
  constructor
  · rintro ⟨a,b,c,g,t⟩
    have i : a = 0 := Fin.ext g
    have j : b = 2 := Fin.ext t
    rw [i,j] at c
    exact c
  exact fun k => ⟨0,2,k,rfl,rfl⟩

theorem separated_strict (irr : Endpoint.Irrationality) : decides threeSeparated strict := by
  have c : decides threeSeparated (fun z => critical (pairAt 3 z) 0 2) :=
    (locate.comp (R := threeSeparated) (Computable.id.pair ((const 0).pair (const 2)))
      (fun _ h => h.2)).iff (fun _ h => active_ends h.1.1)
  have d := c.guarded (exact_read.outer_test irr (fun _ h => h.1.1.2) (fun _ h => h.2))
  refine d.iff fun z hz => ?_
  rw [strict_pair hz.1.1]
  exact ⟨And.right,fun g => ⟨ends hz.1.2 g,g⟩⟩

theorem equality_of_strict {G : Input → Prop} (p : ∀ z, G z → pairData 3 z)
    (s : decides G strict) : decides G equal := by
  apply s.not.iff
  intro z h
  rw [strict_pair (p z h),equal_pair (p z h)]
  exact ⟨fun l => (F_le_L _).antisymm (not_lt.mp l),Eq.not_lt⟩

theorem separated (irr : Endpoint.Irrationality) :
    decides threeSeparated equal ∧ decides threeSeparated strict :=
  ⟨equality_of_strict (fun _ h => h.1.1) (separated_strict irr),separated_strict irr⟩

end Three
end FeedbackProof
end
