module

public import FeedbackRates.Proofs.ExactChart
public import FeedbackRates.Proofs.LogTrial

/-!
# Comparing a pair with a known exterior crossing without a triple-tie oracle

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

open LogTest (σ₀ σ₁ perm_cases)

theorem perm_positive {A : Family 2 3} (h : positiveTri A) (σ : Equiv.Perm (Fin 2)) :
    positiveTri (A ∘ σ) := ⟨fun i => h.1 (σ i),fun i => h.2.1 (σ i),fun i => h.2.2 (σ i)⟩

theorem swap_line (A : Family 2 3) (j : Fin 3) (p : ℝ) :
    line (A ∘ σ₁) j (1-p) = line A j p := by
  simp [line,σ₁]
  ring

theorem reorder {A : Family 2 3} (h : positiveTri A) (k : critical A 0 2)
    {σ : Equiv.Perm (Fin 2)} (g : crossing (exterior (A ∘ σ))) :
    Ready (A ∘ σ) := by
  have z : Ordered (A ∘ σ) := ⟨perm_positive h σ,g⟩
  refine ⟨z,?_⟩
  rcases perm_cases σ with rfl|rfl
  · exact k
  obtain ⟨p,t⟩ := Couple.meet k
  refine (Tri.recognize z.pos.2.1 z.pos.1 (a := 0) (b := 2) (by decide)
    (p := 1-p) ⟨by linarith [t.inter.2],by linarith [t.inter.1]⟩ ?_ (Or.inl z.sep) ?_).1
  · rw [swap_line,swap_line,t.at_a,t.at_b]
  intro j a b
  rw [swap_line,swap_line,t.at_a]
  exact t.other _ a b

def gain (A : Family 2 3) := F A < L A

theorem ExactTriple.orientations (c : ExactTriple T) (h : ∀ x, H x → positiveTri (T x))
    (d : ∀ σ : Equiv.Perm (Fin 2),
      decides (fun x => H x ∧ crossing (exterior (T x ∘ σ))) (fun x => gain (T x ∘ σ))) :
    decides H fun x => gain (T x) := by
  have b (σ : Equiv.Perm (Fin 2)) :=
    (decides.of_comp (D := H) (c.perm σ).cross).guarded (d σ)
  have ok (x) (σ : Equiv.Perm (Fin 2)) : gain (T x ∘ σ) ↔ gain (T x) := by
    rw [gain,gain,(Line.reindex σ).1,(Line.reindex σ).2]
  apply ((b σ₀).or (b σ₁)).iff
  intro x hx
  constructor
  · exact fun w => w.elim (fun e => (ok x σ₀).mp e.2) (fun e => (ok x σ₁).mp e.2)
  intro l
  obtain ⟨σ,j⟩ := ordered (h x hx) (ends (h x hx) l)
  rcases perm_cases σ with rfl|rfl
  · exact Or.inl ⟨j,(ok x σ₀).mpr l⟩
  exact Or.inr ⟨j,(ok x σ₁).mpr l⟩

theorem ExactTriple.outer_test (c : ExactTriple T) (irr : Endpoint.Irrationality)
    (h : ∀ x, H x → positiveTri (T x)) (k : ∀ x, H x → critical (T x) 0 2) :
    decides H fun x => gain (T x) :=
  c.orientations h fun σ =>
    (c.perm σ).ready_test irr fun x hx => reorder (h x hx.1) (k x hx.1) hx.2

end Three
end FeedbackProof
end
