module

public import FeedbackRates.Proofs.HermiteGrid

/-!
# An integral matrix for the complete system of derivatives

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
variable {u v : Fin 2 → ℝ} {δ A U : ℝ}

def GridTable (u v : Fin 2 → ℝ) (N J : ℕ) :=
  table (form (N:=N) u) (form (N:=N) v) J

def GridCut (u v : Fin 2 → ℝ) (N J n : ℕ) :=
  approx n (form (N:=N) u) (form (N:=N) v) J

def multiplier (δ : ℝ) (z : ℂ) (N J : ℕ) := (δ:ℂ)^(N*N) * z^(2*J)

structure Input (f : Frame r x) (D : ℕ) (u v : Fin 2 → ℝ) (z : ℂ) (δ A H : ℝ) : Prop where
  unit : z ≠ 0
  positive : 0 < δ
  base : 1 ≤ H
  size : 1 ≤ A
  mass_left : mass u ≤ A
  mass_right : mass v ≤ A
  money : ∀ N : ℕ, δ^(N*N) ≤ exp (A * N^2) ∧ ∀ i j : Grid N,
      |form u i * form v j| ≤ A*N^2 ∧ Zval (δ^(N*N) * exp (form u i * form v j))
  scalar : price f D H z
  left : ∀ i, price f D H (z * u i)
  right : ∀ i, price f D H (z * v i)

variable {M : ℝ} (h : Input f D u v z δ A H)

include h

theorem Input.exists_matrix (J : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ N : ℕ, ∃ F : (Grid N × Fin J) → (Grid N × Fin J) → Block r,
      Cluster.short (unfoldBlocks F) (2*J*D) (2*(A*N^2)+M*(N+H+1)) ∧
      ∀ i j, acts f (F i j) ((multiplier δ z N J • GridTable u v N J) i j) := by
  obtain ⟨M,d,w⟩ := factor_price f D (2*J)
  refine ⟨M,d,fun N => ?_⟩
  have b : 1 ≤ (N:ℝ)+H+1 := by linarith [h.base,Nat.cast_nonneg (α:=ℝ) N]
  have e := h.scalar.grow le_rfl (show H ≤ (N:ℝ)+H+1 by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have p (i j : Grid N × Fin J) : price f (2*J*D) (2*(A*N^2)+M*(N+H+1))
      ((multiplier δ z N J • GridTable u v N J) i j) := by
    have y := w b e (form_price h.left i.1) (form_price h.right j.1) i.2 j.2
      (by have := i.2.isLt; have := j.2.isLt; omega)
    obtain ⟨l,v'⟩ := (h.money N).2 i.1 j.1
    obtain ⟨a,k⟩ := v'
    have m : |(a:ℝ)| ≤ exp (2*(A*N^2)) := by
      rw [← k,abs_of_pos (by have := h.positive; positivity : 0 < δ^(N*N)*exp _),
        two_mul,Real.exp_add]
      exact mul_le_mul (h.money N).1 (Real.exp_le_exp.mpr ((le_abs_self _).trans l))
        (Real.exp_pos _).le (Real.exp_pos _).le
    have a' : (a:ℂ) = (δ:ℂ)^(N*N)*(exp (form u i.1 * form v j.1):ℂ) := by
      exact_mod_cast k.symm
    apply Eq.mp _ (y.scale m)
    simp only [Matrix.smul_apply,smul_eq_mul,GridTable,table,of_apply,entry,multiplier,
      Complex.ofReal_mul,complex_factor,a']
    congr 1
    ring
  unfold price at p
  choose F a t using p
  exact ⟨F,⟨fun i j => (t i.1 j.1).1 _ _,fun i j => (t i.1 j.1).2 _ _⟩,a⟩
end Hermite
end LogMatrix
end FeedbackProof
end
