module

public import FeedbackRates.Proofs.FiniteComparison

/-!
# Uniform comparison if the exceptional logarithms span a finite-dimensional space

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

def contained (V : Submodule ℚ ℝ) (q : Query) :=
  log (rat q.1) ∈ V ∧ log (rat q.2.1) ∈ V ∧
  log (rat q.2.2.1) ∈ V ∧ log (rat q.2.2.2) ∈ V

theorem finite_container (V : Submodule ℚ ℝ) [FiniteDimensional ℚ V] :
    ∃ n, ∃ (f : Fin n → ℚ), (∀ i, 0 < f i) ∧
    ∀ q, queryData q → contained V q → spanned f q := by
  let S := {x : ℝ | x ∈ V ∧ ∃ p : ℚ, 0 < p ∧ log p = x}
  obtain ⟨b,e,k,r⟩ := exists_linearIndependent ℚ S
  let w (i : b) : V := ⟨i.val,(e i.property).1⟩
  have t : LinearIndependent ℚ w := LinearIndependent.of_comp V.subtype r
  have : Finite b := t.finite
  choose g s u using fun i : b => (e i.property).2
  let f := g ∘ (Finite.equivFin b).symm
  have z : (range fun i => log (f i)) = b := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      change log (g ((Finite.equivFin b).symm i)) ∈ b
      rw [u]
      exact Subtype.property _
    intro hx
    refine ⟨Finite.equivFin b ⟨x,hx⟩,?_⟩
    dsimp only [f,Function.comp_apply]
    rw [Equiv.symm_apply_apply,u]
  refine ⟨_,f,fun i => s _,fun q h a => ?_⟩
  have m (p : ℚ) (l : 1 < p) (y : log p ∈ V) :
      log p ∈ Submodule.span ℚ S := Submodule.subset_span ⟨y,p,zero_lt_one.trans l,rfl⟩
  rw [spanned,z,k]
  exact ⟨h,m _ h.1 a.1,m _ h.2.1 a.2.1,m _ h.2.2.1 a.2.2.1,m _ h.2.2.2 a.2.2.2⟩

def limited := ∃ V : Submodule ℚ ℝ, FiniteDimensional ℚ V ∧
  ∀ q, queryData q → exceptionAt q → contained V q

theorem suffices_finite (h : limited) : Semi queryData exceptionAt := by
  obtain ⟨V,dim,k⟩ := h
  obtain ⟨n,f,p,b⟩ := finite_container V
  apply residual_iff.mpr
  refine ((semi_of_comp ctest).or (certify f)).iff fun q hq => ?_
  rw [matching p hq]
  refine ⟨fun e => e.elim (sound q hq) And.right,fun c => ?_⟩
  exact or_iff_not_imp_left.mpr fun t => ⟨b q hq (k q hq ⟨c,t⟩),c⟩

end LogMatrix
end FeedbackProof
end
