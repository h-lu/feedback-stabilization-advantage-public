module

public import FeedbackRates.Proofs.LineBlocks

/-!
# Simultaneous ordering of the planar pair and all scalars

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Line
open Real (exp log)
open Tri
variable {A : Family m 2} {B : Family 2 2} {P Q : Mat 2} {i j : Fin m}
  {p q x y t s u v : ℝ} {r : Fin 2 → Vec k}

theorem joint [NeZero k] (g : regular B) (h : upper B) (pr : ∀ i j, 0 < r i j) :
    F (extend B r) < L (extend B r) ↔
      ∃ σ : Equiv.Perm (Fin 2), crossTest (B ∘ σ) ∧ scalarTest (B ∘ σ) (r ∘ σ) := by
  have e (σ : Equiv.Perm (Fin 2)) :
      F (extend (B ∘ σ) (r ∘ σ)) < L (extend (B ∘ σ) (r ∘ σ)) ↔
      F (extend B r) < L (extend B r) := by
    change F (extend B r ∘ σ) < L (extend B r ∘ σ) ↔ _
    rw [(reindex σ).1,(reindex σ).2]
  constructor
  · intro f
    obtain ⟨σ,c⟩ := strict_cross g h (from_strict g h pr f).1
    exact ⟨σ,c,(from_strict (rep_reg g σ) (rep_tri h σ) (fun i => pr (σ i))
      ((e σ).mpr f)).2 c.1⟩
  rintro ⟨σ,c,s⟩
  exact (e σ).mp (with_scalars (rep_reg g σ) (rep_tri h σ) (fun i => pr (σ i)) c s)

end Line

theorem prove_lineTest :
  ∀ A : Family 2 2, regular A → upper A →
    (F A < L A ↔ ∃ σ : Equiv.Perm (Fin 2), crossTest (A ∘ σ)) ∧
    ∀ (k : ℕ) (r : Fin 2 → Fin k → ℝ), 0 < k → (∀ i j, 0 < r i j) →
      (F (extend A r) < L (extend A r) ↔
        ∃ σ : Equiv.Perm (Fin 2), crossTest (A ∘ σ) ∧ scalarTest (A ∘ σ) (r ∘ σ)) := by
  intro A g h
  refine ⟨Line.test g h,?_⟩
  intro k r hk pr
  let : NeZero k := ⟨hk.ne'⟩
  exact Line.joint g h pr

end FeedbackProof
end
