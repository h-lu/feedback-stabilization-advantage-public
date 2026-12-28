module

public import FeedbackRates.Proofs.DividedTests

/-!
# Necessary moment tests with a fixed ratio of orders at every positive scale

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

open Real (sqrt)
variable {g C : ℕ}
open LogTest
variable {a : Grid T → ℤ} {q : Query}

def stretch (C : ℕ) := (24576*C^5+1)^2

theorem stretch_pos (C : ℕ) : 0 < stretch C := by unfold stretch; positivity

theorem supply (b : 9 ≤ C) (p : 0 < n) :
    ∃ a, permitted (stretch C*n) C n a :=
  nonempty (Nat.lt_succ_self _) b p rfl

theorem fixed (h : queryData q) (v : constant q ≤ C) (z : 0 < n) :
    (∃ a, permitted (stretch C*n) C n a) ∧
    ∀ a, permitted (stretch C*n) C n a →
      (coincident q → agrees q a n) ∧ ¬ agrees q a (stretch C*n) := by
  refine ⟨supply (big v).1 z, fun a p => ⟨fun d => ?_,rejected h p.1⟩⟩
  exact coincidence h d v (Nat.mul_pos (stretch_pos C) z) p

def separates (q : Query) :=
  ∃ C ≥ constant q, ∃ n > 0, ∃ a, permitted (stretch C*n) C n a ∧ ¬ agrees q a n

theorem sound (h : queryData q) (d : separates q) : ¬ coincident q := by
  obtain ⟨C,c,n,z,a,m,w⟩ := d
  exact fun r => w (((fixed h c z).2 a m).1 r)

theorem sufficient (f : ∀ q, queryData q → ¬ test q → separates q) : Rigidity := by
  rw [rigidity_iff]
  exact fun q h e => sound h (f q h e.2) e.1

theorem common {S : Type} [Fintype S] {φ : S → Query}
    (h : ∀ s, queryData (φ s)) (l : ∀ s, coincident (φ s)) (n : ℕ) (p : 0 < n) :
    ∃ C, ∃ a, permitted (stretch C*n) C n a ∧
      ∀ s, agrees (φ s) a n ∧ ¬ agrees (φ s) a (stretch C*n) := by
  let M := Finset.univ.sup (fun s => constant (φ s)) + 9
  obtain ⟨a,b⟩ := supply (by unfold M; omega : 9 ≤ M) p
  refine ⟨M,a,b,fun s => ?_⟩
  have k : constant (φ s) ≤ M :=
    (Finset.le_sup (f:=fun u => constant (φ u)) (Finset.mem_univ s)).trans (Nat.le_add_right ..)
  obtain ⟨w,r⟩ := (fixed (h s) k p).2 a b
  exact ⟨w (l s),r⟩
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
