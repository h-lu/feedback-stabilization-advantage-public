module

public import FeedbackRates.Proofs.PhasesIntegral

/-!
# A finite-test obstruction with neither logarithms nor a tuple of rational bases

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Phases
open Estimate (included energy)
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T J L K : ℕ} {H B Y R : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}

open Sheets
variable [DecidableEq ρ] {Q : Shape ρ}

def respects (Q : Shape ρ) (D L : ℕ) : Prop :=
  ∀ {b d : ℕ} [NeZero b], D.Coprime b → 0 < d →
  ∀ {ι : Type} [Fintype ι] {E : Fin 4 → ρ → ℕ} {w : ι → Cell} {c : ι → ℤ}
    {o : (ρ → Fin b) → ℕ}, permits Q E → (∀ i j, powers E (w i) j ≤ d*b) →
    Function.Injective (label b ∘ (powers E ∘ w)) → (∃ i, c i ≠ 0) →
    tests (powers E ∘ w) w c o → admissible (d*L) c o

def bounded (Q : Shape ρ) : Prop :=
  ∃ D L : ℕ, 0 < D ∧ 0 < L ∧ respects Q D L

theorem structure_bound (u : ∀ i, rationalExp (f i)) (p : ∀ i, 0 < f i)
    (h : LinearIndependent ℚ f) (y : Q.quad f = 0) : bounded Q := by
  obtain ⟨D,d0,v⟩ := independence u h
  obtain ⟨B,a⟩ := Estimate.cost_exists u
  obtain ⟨L,j⟩ := exists_nat_gt B
  have l0 : 0 < L := Nat.cast_pos (α := ℝ) |>.mp (a.1.trans_lt j)
  have cl : Estimate.cost f L := by
    obtain ⟨n,q,w,x,z⟩ := a
    exact ⟨n.trans j.le,q,w,x.trans j.le,z.trans j.le⟩
  refine ⟨D,L,d0,l0,?_⟩
  intro b d inst k m ι ft E w c o allow size inj nz e
  obtain ⟨r,i⟩ := Kummer.marking (NeZero.pos b) u
  apply to_integers (mul_pos m l0)
  rw [Nat.cast_mul]
  exact combine i (v (NeZero.pos _) k i) cl (by positivity) allow p y size inj nz e

theorem failure (e : ¬Q.FixedValue) : bounded Q := by
  unfold Shape.FixedValue at e
  push Not at e
  obtain ⟨f,u,p,h,v⟩ := e
  exact structure_bound u p h ((Q.line_zero _).mp v)

theorem obstruction (e : ¬LogTest.Rigidity) : bounded chain ∨ bounded grid := by
  rw [rigidity_shapes,not_and_or] at e
  exact e.imp failure failure

theorem sufficient (h : ¬bounded chain) (g : ¬bounded grid) : LogTest.Rigidity :=
  of_not_not fun e => (obstruction e).elim h g

end Phases
end Kummer
end FeedbackProof
end
