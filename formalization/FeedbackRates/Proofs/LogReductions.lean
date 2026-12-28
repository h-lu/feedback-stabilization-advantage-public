module

public import FeedbackRates.Proofs.LogExample
public import FeedbackRates.Proofs.LogRows

/-!
# Computable logarithmic reductions in both directions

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

def solves (x : BlockInput) (s : Option (List Query)) :=
  match s with
  | none => ¬ blockStrict x
  | some qs => qs.length ≤ x.2.length ∧ (∀ q ∈ qs, queryData q) ∧
      (blockStrict x ↔ ∀ q ∈ qs, lessLog q)

theorem forward : ∃ f : BlockInput → Option (List Query), Computable f ∧
    ∀ x, lineData x → solves x (f x) := by
  classical
  obtain ⟨f,c,h⟩ := list_queries σ₀
  obtain ⟨g,d,k⟩ := list_queries σ₁
  have b (σ) : ComputablePred (fun x : BlockInput => crossTest (ordered σ x.1)) :=
    computable_cross σ fst
  refine ⟨_,Eff.choose (b σ₀) (optionSome c)
    (Eff.choose (b σ₁) (optionSome d) (const none)),fun x hx => ?_⟩
  split_ifs with e t
  · exact h x hx e
  · exact k x hx t
  change ¬blockStrict x
  intro v
  obtain ⟨σ,a,_⟩ := (block hx.1.1.2 hx.2 hx.1.2.1 hx.1.2.2).mp v
  rcases perm_cases σ with rfl|rfl
  · exact e a
  exact t a

end LogTest

theorem prove_logReductions :
  (∃ f : BlockInput → Option (List Query), Computable f ∧ ∀ x, lineData x →
    match f x with
    | none => ¬ blockStrict x
    | some qs => qs.length ≤ x.2.length ∧ (∀ q ∈ qs, queryData q) ∧
        (blockStrict x ↔ ∀ q ∈ qs, lessLog q)) ∧
  ∃ g : Query → BlockInput, Computable g ∧ ∀ q, queryData q →
    lineData (g q) ∧ (g q).2.length = 1 ∧ unimod (plane (g q).1) ∧
      (lessLog q ↔ blockStrict (g q)) := by
  exact ⟨LogTest.forward,LogTest.encode,LogTest.computable_encode,LogTest.reduction⟩

end FeedbackProof
end
