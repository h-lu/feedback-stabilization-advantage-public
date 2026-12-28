module

public import FeedbackRates.Proofs.DecisionRules
public import FeedbackRates.Proofs.RealFinite

/-!
# Closure of decisions under guarded cases and finite lists

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Eff Computable
variable {X Y : Type} [Primcodable X] [Primcodable Y]
  {D p q R : X → Prop}

theorem decides.restrict (h : decides D p) (e : ∀ x, R x → D x) : decides R p :=
  h.comp Computable.id e

theorem decides.and (h : decides D p) (g : decides D q) : decides D fun x => p x ∧ q x :=
  semi_both (h.sides.1.and g.sides.1) ((h.sides.2.or g.sides.2).iff fun _ _ => not_and_or.symm)

theorem decides.or (h : decides D p) (g : decides D q) : decides D fun x => p x ∨ q x :=
  semi_both (h.sides.1.or g.sides.1) ((h.sides.2.and g.sides.2).iff fun _ _ => not_or.symm)

theorem decides.guarded (h : decides D p) (g : decides (fun x => D x ∧ p x) q) :
    decides D fun x => p x ∧ q x := by
  apply semi_both (h.sides.1.guarded g.sides.1)
  apply (h.sides.2.or (h.sides.1.guarded g.sides.2)).iff
  intro x _
  by_cases k : p x <;> simp [k]

theorem decides.split (h : decides D p) (a : decides (fun x => D x ∧ p x) q)
    (b : decides (fun x => D x ∧ ¬ p x) q) : decides D q := by
  apply ((h.guarded a).or (h.not.guarded b)).iff
  intro x _
  by_cases k : p x <;> simp [k]

theorem decides.list {l : X → List Y} {r : X → Y → Prop} (c : Computable l)
    (h : decides (fun t : X × Y => D t.1 ∧ t.2 ∈ l t.1) (fun t => r t.1 t.2)) :
    decides D (fun x => ∀ y ∈ l x, r x y) := by
  apply semi_both (semi_all_mem c h.sides.1)
  apply (semi_ex_mem (r := fun x y => ¬ r x y) c h.sides.2).iff
  intro x _
  simp only [not_forall,exists_prop]

end FeedbackProof
end
