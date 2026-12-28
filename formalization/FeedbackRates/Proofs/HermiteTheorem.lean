module

public import FeedbackRates.Proofs.HermiteExtension

/-!
# Two transcendence degrees for a rational-valued exponential grid

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}
open IntermediateField Module

theorem finite_frame [Fintype ι] (a : Transcendental ℚ x) (t : ι → ℝ)
    (p : ∀ i, IsAlgebraic (base x) (t i)) :
    ∃ r : ℕ, ∃ f : Frame r x, ∃ z : ℂ, z ≠ 0 ∧
      ∃ (D : ℕ) (H : ℝ), 0 < D ∧ 1 ≤ H ∧ ∀ i, price f D H (z*t i) := by
  let S := IntermediateField.adjoin (base x) (Set.range t)
  have : Finite ↥(Set.range t) := Set.finite_coe_iff.mpr (Set.finite_range t)
  have : FiniteDimensional (base x) S :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨i,rfl⟩
      exact (p i).isIntegral)
  have q : 0 < Module.finrank (base x) S := Module.finrank_pos
  let r := Module.finrank (base x) S - 1
  let b : Basis (Fiber r) (base x) S :=
    (Module.finBasis (base x) S).reindex (finCongr (by unfold r; omega))
  let v (i : ι) : S := ⟨t i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  exact ⟨r,ofBasis b a,family b a v⟩

theorem transcendence (a : Transcendental ℚ x) {u v : Fin 2 → ℝ}
    (d : LinearIndependent ℚ u) (e : LinearIndependent ℚ v)
    (g : ∀ i j, rationalExp (u i * v j))
    (l : ∀ i, IsAlgebraic (base x) (u i)) (w : ∀ i, IsAlgebraic (base x) (v i)) :
    False := by
  let t : Option (Fin 2 ⊕ Fin 2) → ℝ
    | none => 1
    | some (.inl i) => u i
    | some (.inr i) => v i
  have p : ∀ i, IsAlgebraic (base x) (t i) := by
    rintro (_|i|j)
    · exact isAlgebraic_one
    · exact l i
    · exact w j
  obtain ⟨r,f,z,k,D,H,q,a',m⟩ := finite_frame a t p
  obtain ⟨δ,A,δp,b,u',v',c⟩ := common g
  exact obstruction d e a q (f:=f) (δ:=δ) (A:=A) (H:=H) (z:=z)
    ⟨k,δp,a',b,u',v',c,by simpa [t] using m none,
      fun i => m (some (.inl i)),fun j => m (some (.inr j))⟩
end Hermite
end LogMatrix
end FeedbackProof
end
