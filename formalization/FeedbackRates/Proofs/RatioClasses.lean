module

public import FeedbackRates.Proofs.FiniteExceptions

/-!
# Changing the basis of an irrational ratio by a rational projective transformation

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

def direction (α : ℝ) := {z : ℝ | rationalExp z ∧ rationalExp (α*z)}

theorem small_basis (i : Irrational α) :
    ∃ b : Set ℝ, b.Finite ∧ Submodule.span ℚ b = Submodule.span ℚ (direction α) := by
  obtain ⟨b,k,w,l⟩ := exists_linearIndependent ℚ (direction α)
  refine ⟨b,finite_coe_iff.mp ?_,w⟩
  by_contra h
  let : Infinite b := ⟨h⟩
  let g : Fin 3 → b := fun j => Infinite.natEmbedding b j.val
  have p : Function.Injective g := (Infinite.natEmbedding b).injective.comp Fin.val_injective
  have m := logs_indep (x := α) (y := 1) one_ne_zero (by simpa)
  apply six m (l.comp g p)
  intro j a
  have e := k (g a).property
  fin_cases j
  · exact e.2
  change rationalExp (1 * (g a).val)
  rw [one_mul]
  exact e.1

theorem finite_pairs (i : Irrational α) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ z ∈ direction α,
      z ∈ Submodule.span ℚ s ∧ α*z ∈ Submodule.span ℚ s := by
  obtain ⟨a,u,k⟩ := small_basis i
  obtain ⟨b,v,m⟩ := small_basis i.inv
  refine ⟨a ∪ b,u.union v,fun z h => ?_⟩
  rw [Submodule.span_union,k,m]
  refine ⟨Submodule.mem_sup_left (Submodule.subset_span h),
    Submodule.mem_sup_right (Submodule.subset_span ?_)⟩
  exact ⟨h.2,by rw [inv_mul_cancel_left₀ i.ne_zero]; exact h.1⟩

/-- Denominators of a rational matrix can be cleared simultaneously. -/
def relatedSlope (α β : ℝ) := ∃ a b c d : ℤ, a*d ≠ b*c ∧
    β*((a:ℝ)+b*α) = (c:ℝ)+d*α

theorem recover (V : Submodule ℚ ℝ) {a b c d : ℤ} (h : a*d ≠ b*c)
    (u : (a:ℝ)*x + b*y ∈ V) (v : (c:ℝ)*x + d*y ∈ V) :
    x ∈ V ∧ y ∈ V := by
  have n : ((a:ℚ)*d-b*c) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  constructor
  · apply (V.smul_mem_iff n).mp
    convert V.sub_mem (V.smul_mem (d:ℚ) u) (V.smul_mem (b:ℚ) v) using 1
    simp only [Rat.smul_def]
    push_cast
    ring
  apply (V.smul_mem_iff n).mp
  convert V.sub_mem (V.smul_mem (a:ℚ) v) (V.smul_mem (c:ℚ) u) using 1
  simp only [Rat.smul_def]
  push_cast
  ring

theorem control (i : Irrational β) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ α, relatedSlope α β → ∀ x ∈ direction α,
      x ∈ Submodule.span ℚ s ∧ α*x ∈ Submodule.span ℚ s := by
  obtain ⟨s,k,r⟩ := finite_pairs i
  refine ⟨s,k,?_⟩
  rintro α ⟨a,b,c,d,h,e⟩ x ⟨u,v⟩
  have w : β*((a:ℝ)*x+b*(α*x)) = (c:ℝ)*x+d*(α*x) := by
    linear_combination x * e
  obtain ⟨p,q⟩ := r _ ⟨combination u v a b,by rw [w]; exact combination u v c d⟩
  rw [w] at q
  exact recover _ h p q

end LogMatrix
end FeedbackProof
end
