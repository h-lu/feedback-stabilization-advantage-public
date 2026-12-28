module

public import FeedbackRates.Proofs.LogCoincidence
public import FeedbackRates.Proofs.LogReductions
public import FeedbackRates.Proofs.DecisionCases

/-!
# Uniform decisions with one invariant line and arbitrary scalar blocks

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

theorem plane_decision : decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict := by
  apply (decides.of_comp (Eff.or (computable_cross σ₀ Computable.id)
    (computable_cross σ₁ Computable.id))).iff
  intro z hz
  rw [planeStrict,planar hz.1.2 hz.2]
  constructor
  · exact fun e => e.elim (fun c => ⟨σ₀,c⟩) (fun c => ⟨σ₁,c⟩)
  rintro ⟨σ,c⟩
  rcases perm_cases σ with rfl|rfl
  · exact Or.inl c
  exact Or.inr c

theorem block_queries : ∃ f : BlockInput → List Query, Computable f ∧
    ∀ x, lineData x → (∀ q ∈ f x, queryData q) ∧ (blockStrict x ↔ ∀ q ∈ f x, lessLog q) := by
  obtain ⟨f,c,e⟩ := forward
  refine ⟨_,getD c (const [no]),fun x hx => ?_⟩
  have k := e x hx
  cases h : f x with
  | none =>
    rw [h] at k
    change ¬blockStrict x at k
    simp [no_ok.1,no_ok.2,k]
  | some l =>
    rw [h] at k
    exact k.2

theorem block_decision (d : decides queryData lessLog) : decides lineData blockStrict := by
  obtain ⟨f,c,e⟩ := block_queries
  have h : decides lineData (fun x => ∀ q ∈ f x, lessLog q) :=
    decides.list c (d.comp snd (fun _ k => (e _ k.1).1 _ k.2))
  exact h.iff fun _ hx => (e _ hx).2.symm


theorem algorithm_of_rigidity (rigid : Rigidity) :
  decides queryData lessLog ∧
  decides queryData (fun q => Real.log (rat q.2.2.1) / Real.log (rat q.1) =
    Real.log (rat q.2.2.2) / Real.log (rat q.2.1)) ∧
  decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict ∧
  decides lineData blockStrict ∧
  decides lineData (fun x => F (extend (plane x.1) (extras x)) = L (extend (plane x.1) (extras x))) := by

  have l := compare_decision rigid
  have h := block_decision l
  refine ⟨l,equal_decision rigid,plane_decision,h,h.not.iff ?_⟩
  intro x _
  let : NeZero (2 + x.2.length) := ⟨by omega⟩
  exact ⟨fun n => (F_le_L _).antisymm (not_lt.mp n),Eq.not_lt⟩

end LogTest
end FeedbackProof
end
