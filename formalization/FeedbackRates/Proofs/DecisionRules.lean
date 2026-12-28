module

public import FeedbackRates.Proofs.EffectiveNames

/-!
# Closure rules for partial decisions on a promise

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
  {D p q : X → Prop} {R : Y → Prop}

theorem decides.sides (h : decides D p) : Semi D p ∧ Semi D (fun x => ¬ p x) := by
  obtain ⟨g,k,e⟩ := h
  constructor
  · refine ⟨_,re_graph k (const true),fun x hx => ?_⟩
    obtain ⟨b,w,l⟩ := e x hx
    rw [← l]
    exact ⟨Part.mem_unique w,fun a => a ▸ w⟩
  refine ⟨_,re_graph k (const false),fun x hx => ?_⟩
  obtain ⟨b,w,l⟩ := e x hx
  dsimp only
  rw [← l]
  cases b
  · exact iff_of_true w (by decide)
  exact iff_of_false (fun r => Bool.false_ne_true (Part.mem_unique r w)) (by simp)

theorem decides.iff (h : decides D p) (e : ∀ x, D x → (p x ↔ q x)) : decides D q := by
  obtain ⟨g,k,b⟩ := h
  exact ⟨g,k,fun x hx => by rw [← e _ hx]; exact b x hx⟩

theorem decides.comp {f : Y → X} (h : decides D p) (c : Computable f)
    (e : ∀ y, R y → D (f y)) : decides R fun y => p (f y) := by
  obtain ⟨g,k,b⟩ := h
  exact ⟨_,k.comp c,fun y hy => b _ (e y hy)⟩

theorem decides.not (h : decides D p) : decides D fun x => ¬ p x :=
  semi_both h.sides.2 (h.sides.1.iff fun _ _ => not_not.symm)

theorem decides.of_comp (h : ComputablePred p) : decides D p :=
  semi_both (semi_of_comp h) (semi_of_comp h.not)

end FeedbackProof
end
