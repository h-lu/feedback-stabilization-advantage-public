module

public import FeedbackRates.Proofs.SwapEndpoints

/-!
# The planar semidecision including singular and repeated letters

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable Plane
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

def vertexCost (z : Input) :=
  min (avg (costs (plane z)) (lo z)) (avg (costs (plane z)) (hi z))

theorem both_avg {p : X → ℝ} {c : X → Vec 2} (hp : Both D p)
    (hc : ∀ i, Both D (fun x => c x i)) : Both D (fun x => avg (c x) (p x)) :=
  ((Both.one.sub hp).mul (hc 0)).add (hp.mul (hc 1))

theorem both_vertex (h : computesLeft) : Both contracted vertexCost := by
  have c := costs_both (D := contracted) Computable.id (fun _ b => b.1.2)
  exact (both_avg (both_lo h) c).min (both_avg (both_hi h) c)

theorem strict_on (h : computesLeft) : Semi contracted planeStrict := by
  have p : ∀ z, contracted z → regular (plane z) := fun _ b => b.1.2
  have s := semi_K (const 2) (normal_letters Computable.id p)
    (real_pair (costs_both Computable.id p)) (both_vertex h)
    (fun _ b => by rw [letter_pair]; exact normal_unit (p _ b))
  apply s.iff
  intro z d
  have e := strict_iff (normal_unit (p z d)) (costs (plane z))
  rw [restore,Balance.formula (normal_unit (p z d)) (known d)] at e
  rw [letter_pair,price_pair]
  exact e.symm

theorem regular_decision {z : X → Input} (cz : Computable z) :
    ComputablePred fun x => regular (plane (z x)) := by
  have a (i : Fin 2) := ((read_pair cz i).det.eq Exact.zero).not
  apply (Eff.and (a 0) (a 1)).of_eq
  intro x
  exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2,fun h => ⟨h 0,h 1⟩⟩

theorem plane_semidecision (h : computesLeft) : Semi (pairData 2) planeStrict := by
  have c : Semi (pairData 2) fun z => regular (plane z) :=
    semi_of_comp (regular_decision Computable.id)
  have b : Semi invPair fun z => F (normal (plane z)) < 1 :=
    plane_contract Computable.id (fun _ h => h.2)
  apply (c.guarded (b.guarded (strict_on h))).iff
  intro z _
  refine ⟨fun t => t.2.2,fun t => ?_⟩
  have r : regular (plane z) := by
    by_contra n
    exact (show F (plane z) < L (plane z) from t).ne ((prove_equalCosts _).1 n)
  exact ⟨r,necessary r t,t⟩

end Cut
end FeedbackProof
end
