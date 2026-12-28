module

public import FeedbackRates.Proofs.QuadraticTransfer

/-!
# A finite matrix criterion for ruling out a logarithmic relation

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

variable {R : Type} [CommRing R]

namespace Shape
variable (q : Shape ι) [DecidableEq ι]

open Estimate Matrix

variable [Fintype ι] {x : ι → ℝ} {n m J : ℕ}


/-- The lower bound on phase rank required for every finite-index packet and every
bounded mask. The mask is chosen before the final embedding. -/
def Testing (x : ι → ℝ) (C : ℝ) (H : Subgroup G) (D : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : ι → A, marked n x r → ∀ h : ι → ℕ,
  ∀ m : ℕ, 0 < m → n ∣ m^2 → ∀ f : ι → A, marked (m^2) x f →
  ∀ Y : ℝ, ∀ Z : Matrix (Box m) (Box m) A, controlled Z Y →
  ∀ k : ℕ, (↑(H.index * n^(Fintype.card ι + 1)) : ℝ) * precision C Y m < k →
    ∃ g : G, g ∈ H ∧ sends n r (fun i => D*h i) g ∧
      (Z ⊙ q.weightTable f m).rank ≤ 2*(q.priceOf Z x f g * k)

theorem testing (h : q.quad x = 0) (a : ∀ i, rationalExp (x i))
    (u : LinearIndependent ℚ x) {C : ℝ} (c : Estimate.cost x C)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ D : ℕ, 0 < D ∧ q.Testing x C H D := by
  obtain ⟨D,l,o⟩ := stable a u H
  refine ⟨D,l,?_⟩
  intro n p r e j m b _ f d Y Z y k w
  obtain ⟨s,v⟩ := packet (o p e j)
  have : NeZero n := ⟨p.ne'⟩
  obtain ⟨l',p'⟩ := lock_index H e
  have t := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr p')
    (precision_ok c.1 y.nonnegative m)).trans_lt w
  obtain ⟨g,z,i⟩ := q.weighted c h (u.ne_zero _) b d s y t
  exact ⟨g,(v g z).1,(v g z).2,i⟩

/-- An isolating family would give uniformly small phase ranks on an entire
packet while the evaluation at the given radicals keeps large rank. -/
def Isolates (x : ι → ℝ) : Prop :=
  ∀ C : ℝ, Estimate.cost x C → ∃ H : Subgroup G, H.FiniteIndex ∧
    ∀ D : ℕ, 0 < D → ¬q.Testing x C H D

theorem of_isolation (h : ∀ x : ι → ℝ, (∀ i, rationalExp (x i)) → (∀ i, 0 < x i) →
    LinearIndependent ℚ x → q.Isolates x) : q.FixedValue := by
  intro x a p u z
  obtain ⟨C,c⟩ := cost_exists a
  obtain ⟨H,f,j⟩ := h x a p u C c
  obtain ⟨D,l,o⟩ := q.testing ((q.line_zero _).mp z) a u c H
  exact j D l o

def PassesTests : Prop :=
  ∃ x : ι → ℝ, (∀ i, rationalExp (x i)) ∧ (∀ i, 0 < x i) ∧ LinearIndependent ℚ x ∧
    q.quad x = 0 ∧ ∀ C : ℝ, Estimate.cost x C →
      ∀ H : Subgroup G, H.FiniteIndex → ∃ D : ℕ, 0 < D ∧ q.Testing x C H D

theorem passes_iff : q.PassesTests ↔ ¬q.FixedValue := by
  constructor
  · rintro ⟨x,a,p,u,z,_⟩ v
    exact v x a p u ((q.line_zero _).mpr z)
  intro h
  unfold FixedValue at h
  push Not at h
  obtain ⟨x,a,p,u,z⟩ := h
  have k := (q.line_zero _).mp z
  exact ⟨x,a,p,u,k,fun _ c H _ => q.testing k a u c H⟩

end Shape

theorem phase_criterion : ¬LogTest.Rigidity ↔ chain.PassesTests ∨ grid.PassesTests := by
  rw [rigidity_shapes,Shape.passes_iff,Shape.passes_iff]
  tauto

end Kummer
end FeedbackProof
end
