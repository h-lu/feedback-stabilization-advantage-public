module

public import FeedbackRates.Proofs.GlobalJetComparison

/-!
# A coefficient-height-free obstruction with arbitrary independent choices of branch lifts

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}


open Kummer (G Shape marked primitive)
open Kummer.Estimate (conjugate)
open Kummer.Sheets (permits)
open Patch (Cell)
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {Q : Shape ρ} {f : ρ → ℝ}

def respects (Q : Shape ρ) (D C : ℕ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {b : ℕ} [NeZero b]
    {J K s d : ℕ} {E : Fin 4 → ρ → ℕ} {w : ι → Cell} {l : ι → Fin b}
    {V : Matrix κ ι Kummer.A} {o : κ → ℕ} {F : Label ρ b → Choice ι},
    D.Coprime b → 0 < J → 0 < K → J ≤ 2^s*K → permits Q E →
    (∀ i j, Kummer.Sheets.powers E (w i) j ≤ d*b) →
    Function.Injective (fun i => (Kummer.Sheets.powers E (w i),l i)) →
    (∀ a i, IsIntegral ℤ (V a i)) → (∀ a, o a ≤ J) → ample (conjugate V 1) o K →
    (∀ t, allowed w (Kummer.Sheets.powers E ∘ w) l t (conjugate V 1) o J (F t)) →
    limit F K (d*C) s

def property (Q : Shape ρ) : Prop :=
  ∃ D C : ℕ, 0 < D ∧ 0 < C ∧ respects Q D C

theorem data (u : ∀ i, rationalExp (f i)) (p : ∀ i, 0 < f i) (h : LinearIndependent ℚ f)
    (q : Q.quad f = 0) : property Q := by
  obtain ⟨D,d,m⟩ := Kummer.Transfer.batch u h
  obtain ⟨B,v⟩ := Kummer.Estimate.cost_exists u
  obtain ⟨C,j⟩ := exists_nat_gt B
  have c : 0 < C := Nat.cast_pos (α:=ℝ) |>.mp (v.1.trans_lt j)
  have z : Kummer.Estimate.cost f C := by
    obtain ⟨b,q,u,l,w⟩ := v
    exact ⟨b.trans j.le,q,u,l.trans j.le,w.trans j.le⟩
  refine ⟨D,C,d,c,?_⟩
  intro ι κ _ _ b _ J K s d E w l V o F cp pj pk js perm size inj i e a r
  obtain ⟨x,t⟩ := Kummer.marking (NeZero.pos b) u
  obtain ⟨τ,batch⟩ := m (NeZero.pos b) cp t
  exact compare pj pk js z p q perm h t batch size inj i e a r

theorem failure (e : ¬Q.FixedValue) : property Q := by
  unfold Shape.FixedValue at e
  push Not at e
  obtain ⟨f,u,p,h,y⟩ := e
  exact data u p h ((Q.line_zero _).mp y)

theorem obstruction (e : ¬LogTest.Rigidity) :
    property Kummer.chain ∨ property Kummer.grid := by
  rw [Kummer.rigidity_shapes,not_and_or] at e
  exact e.imp failure failure

theorem sufficient (h : ¬property Kummer.chain) (g : ¬property Kummer.grid) :
    LogTest.Rigidity := of_not_not fun e => (obstruction e).elim h g

end LogMatrix.GlobalJet
end FeedbackProof
end
