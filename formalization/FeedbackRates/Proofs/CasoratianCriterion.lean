module

public import FeedbackRates.Proofs.CasoratianArithmetic

/-!
# A finite rank obstruction on the two possible shapes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}
variable {t : ι → ℝ} {E : ℕ}
variable {A D : ℕ} {S R : ℝ}
variable [Fintype κ] {T : ℕ} {δ : ℝ}
open Kummer (Shape)
open Kummer.Sheets (permits transform substitute)
open Kummer.Estimate (cost pair_bound pairing)
open Patch (linear Cell coordinate cone)
variable {ρ : Type} [Fintype ρ] {f : ρ → ℝ} {E' : Fin 4 → ρ → ℕ}
  {w : ι → Cell} {v : ι → ρ → ℕ} {Q : Shape ρ}

variable [DecidableEq ρ] {s r C : ℕ}

def respects (Q : Shape ρ) (C : ℕ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {J K d T s r : ℕ} {E : Fin 4 → ρ → ℕ}
    {w : ι → Cell} {V : Matrix κ ι ℂ} {o : κ → ℕ},
    0 < J → 0 < K → 0 < T → J ≤ 2^s*K → permits Q E →
    (∀ i j, Kummer.Sheets.powers E (w i) j ≤ d) →
    Function.Injective (Kummer.Sheets.powers E ∘ w) →
    (∀ u i, V u i ∈ integral) → (∀ u, o u ≤ J) → ample V o K →
    ∃ x y : ℕ, x ≤ Fintype.card ι * J ∧ y ≤ Fintype.card ι * J ∧
      condition (Fintype.card ι) K T (d*C) s r
        (moments (fun i => linear (w i) x y) V o).rank

def property (Q : Shape ρ) : Prop := ∃ C : ℕ, 0 < C ∧ respects Q C

theorem compare (l : Kummer.Estimate.cost f C) (p : ∀ i, 0 < f i)
    (h : LinearIndependent ℚ f) (y : Q.quad f = 0) : respects Q C := by
  intro ι κ _ _ J K d T s r E w V o j k e js z g a v u b
  let D := Kummer.Sheets.powers E ∘ w
  let t := pairing 1 f ∘ D
  obtain ⟨P,H⟩ := substitute z p y
  obtain ⟨x,y,c₁,c₂,i⟩ := cone_samples V u P H w
  rw [← lift] at i
  obtain ⟨n,q,bn,yn⟩ := lattice (v:=D) l g
  have m (i) : |t i| ≤ ((d*C:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact pair_bound (a:=D i) Nat.one_pos l (fun z => by rw [mul_one]; exact g i z)
  rw [← Nat.cast_mul] at bn
  exact ⟨x,y,c₁,c₂,ranks j k e js ((pair_injective h).comp a) m q bn yn v u b i⟩

theorem obstruction_at (e : ¬Q.FixedValue) : property Q := by
  unfold Shape.FixedValue at e
  push Not at e
  obtain ⟨f,u,p,h,y⟩ := e
  obtain ⟨B,v⟩ := Kummer.Estimate.cost_exists u
  obtain ⟨C,m⟩ := exists_nat_gt B
  have c : 0 < C := Nat.cast_pos (α:=ℝ) |>.mp (v.1.trans_lt m)
  have z : Kummer.Estimate.cost f C := by
    obtain ⟨b,q,u,l,w⟩ := v
    exact ⟨b.trans m.le,q,u,l.trans m.le,w.trans m.le⟩
  exact ⟨C,c,compare z p h ((Q.line_zero _).mp y)⟩

theorem obstruction (e : ¬LogTest.Rigidity) :
    property Kummer.chain ∨ property Kummer.grid := by
  rw [Kummer.rigidity_shapes,not_and_or] at e
  exact e.imp obstruction_at obstruction_at

theorem sufficient (h : ¬property Kummer.chain) (g : ¬property Kummer.grid) :
    LogTest.Rigidity := of_not_not fun e => (obstruction e).elim h g

end LogMatrix.Casoratian
end FeedbackProof
end
