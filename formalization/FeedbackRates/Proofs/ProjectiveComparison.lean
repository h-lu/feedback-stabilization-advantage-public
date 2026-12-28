module

public import FeedbackRates.Proofs.RatioClasses

/-!
# Comparison from finitely many classes of exceptional logarithm ratios

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

open Eff Computable LogTest
variable {T L : Type} [Primcodable T] {P : T → Prop}

def meets (q : Query) (β : ℝ) :=
  relatedSlope (log (rat q.2.2.1) / log (rat q.1)) β ∨
  relatedSlope (log (rat q.1) / log (rat q.2.1)) β

def finiteClasses := ∃ s : Set ℝ, s.Finite ∧ (∀ β ∈ s, Irrational β) ∧
    ∀ q, queryData q → exceptionAt q → ∃ β ∈ s, meets q β

theorem inside (k : 1 < X) (l : 1 < U) (v : log U / log X = α) :
    log X ∈ direction α := by
  rw [div_eq_iff (Real.log_pos (show (1:ℝ) < X by exact_mod_cast k)).ne'] at v
  exact ⟨rational_log k,by rw [← v]; exact rational_log l⟩

theorem class_limited (h : finiteClasses) : limited := by
  obtain ⟨s,k,g,r⟩ := h
  choose f u w using fun b : s => control (g b.val b.property)
  let V := Submodule.span ℚ (⋃ b, f b)
  have : Finite s := finite_coe_iff.mpr k
  refine ⟨V,FiniteDimensional.span_of_finite ℚ (finite_iUnion u),?_⟩
  intro q e j
  obtain ⟨z,p,hz⟩ := r q e j
  obtain ⟨x,y,u,v⟩ := e
  let b : s := ⟨z,p⟩
  have m : Submodule.span ℚ (f b) ≤ V := Submodule.span_mono (subset_iUnion _ _)
  have t {A B : ℚ} (k : 1 < A) (l : 1 < B) (i : relatedSlope (log B / log A) z) :
      log A ∈ V ∧ log B ∈ V := by
    obtain ⟨a,c⟩ := w b _ i _ (inside k l rfl)
    rw [div_mul_cancel₀ _ (Real.log_pos (show (1:ℝ) < A by exact_mod_cast k)).ne'] at c
    exact ⟨m a,m c⟩
  rcases hz with h|h
  · obtain ⟨a,c⟩ := t x u h
    obtain ⟨d,k⟩ := t y v (by rw [← show log (rat q.2.2.1) / log (rat q.1) =
      log (rat q.2.2.2) / log (rat q.2.1) from j.1]; exact h)
    exact ⟨a,d,c,k⟩
  obtain ⟨a,c⟩ := t y x h
  obtain ⟨d,k⟩ := t v u (by rw [← (alternate x y v).mpr j.1]; exact h)
  exact ⟨c,a,k,d⟩

theorem projective_decide (h : finiteClasses) :
    decides queryData coincident ∧ decides queryData lessLog :=
  from_equality (fun _ => id) (residual_iff.mp (suffices_finite (class_limited h)))

end LogMatrix
end FeedbackProof
end
