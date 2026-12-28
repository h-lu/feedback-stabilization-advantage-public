module

public import FeedbackRates.Proofs.OrbitDiskBits

/-!
# A finite rank obstruction with polynomial coefficients for both logarithmic shapes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {Q : Shape ρ} {f : ρ → ℝ}

def passes (Q : Shape ρ) (q : ρ → ℚ) (C₀ L : ℕ) :=
  ∀ m D : ℕ, 0 < m → 0 < D → ∃ᶠ j in atTop, ∀ b : ℕ, ∀ [NeZero b],
    L.Coprime b → ∃ (ζ : A) (y : ρ → A), IsPrimitiveRoot ζ b ∧
      (∀ i, y i ^ b = q i) ∧ testsAt Q C₀ m D j ζ y b

def property (Q : Shape ρ) :=
  ∃ (q : ρ → ℚ) (C₀ L : ℕ), (∀ i, 1 < q i) ∧ Function.Injective (Sheets.productAt q) ∧
    0 < C₀ ∧ 0 < L ∧ passes Q q C₀ L

theorem necessary (v : ∀ i, rationalExp (f i)) (p : ∀ i, 0 < f i)
    (a : LinearIndependent ℚ f) (z : Q.quad f = 0) : property Q := by
  have w' := v
  choose q u using w'
  obtain ⟨L,l,s⟩ := Transfer.batch v a
  obtain ⟨B,w⟩ := cost_exists v
  obtain ⟨C₀,t⟩ := exists_nat_gt (max B |ratio Q f|)
  have h := (le_max_left _ _).trans_lt t
  have k := (le_max_right _ _).trans t.le
  have c : Estimate.cost f C₀ := by
    obtain ⟨i,r,b,y,d⟩ := w
    exact ⟨i.trans h.le,r,b,y.trans h.le,d.trans h.le⟩
  refine ⟨q,C₀,L,?_,Sheets.free u a,Nat.cast_pos.mp (w.1.trans_lt h),l,?_⟩
  · intro i
    have g := Real.one_lt_exp_iff.mpr (p i)
    rw [u] at g
    exact_mod_cast g
  intro m D pm pd
  apply (uniform (parameter Q v a) pm pd).mono
  intro j y b _ e
  have pb := NeZero.pos b
  obtain ⟨ζ,o,_⟩ := primitive_lift pb
  obtain ⟨r,r'⟩ := marking pb v
  obtain ⟨ψ,o'⟩ := s pb e r'
  exact ⟨ζ,r,Facing.primitive_at pb o,fun i => constant_power pb (u i) (r' i).2,
    tested (a.ne_zero _) z pm y c r' o o' k⟩

theorem failed_shape (n : ¬Q.FixedValue) : property Q := by
  unfold Shape.FixedValue at n
  push Not at n
  obtain ⟨f,v,p,a,e⟩ := n
  exact necessary v p a ((Q.line_zero _).mp e)

theorem obstruction (n : ¬LogTest.Rigidity) : property chain ∨ property grid := by
  rw [rigidity_shapes,not_and_or] at n
  exact n.imp failed_shape failed_shape

theorem sufficient (c : ¬property chain) (d : ¬property grid) : LogTest.Rigidity :=
  of_not_not fun n => (obstruction n).elim c d
end Kummer.OrbitDisk
end FeedbackProof
end
