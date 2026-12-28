module

public import FeedbackRates.Proofs.HermiteOrders

/-!
# Arithmetic and height bounds for the two grids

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

abbrev Grid (N : ℕ) := Fin 2 → Fin N

theorem count (N : ℕ) : Fintype.card (Grid N) = N*N := by simp [Grid,sq]

theorem common (h : ∀ i j, rationalExp (u i * v j)) :
    ∃ δ A : ℝ, 0 < δ ∧ 1 ≤ A ∧ mass u ≤ A ∧ mass v ≤ A ∧
      ∀ N : ℕ, δ^(N*N) ≤ exp (A * N^2) ∧ ∀ i j : Grid N,
      |form u i * form v j| ≤ A*N^2 ∧ Zval (δ^(N*N) * exp (form u i * form v j)) := by
  obtain ⟨δ,p,g⟩ := funded h
  let A := max (max 1 (log δ)) (max (mass u*mass v) (max (mass u) (mass v)))
  have e : log δ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have m : mass u * mass v ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have l : max (mass u) (mass v) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ,A,p,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans l,(le_max_right _ _).trans l,fun N => ⟨?_,fun i j => ⟨?_,g _ _⟩⟩⟩
  · rw [show A * (N:ℝ)^2 = ((N*N:ℕ):ℝ)*A by push_cast; ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ p.le ((Real.log_le_iff_le_exp p).mp e) _
  rw [abs_mul]
  apply (mul_le_mul (LogMatrix.radius i u) (LogMatrix.radius j v) (abs_nonneg _)
    (mul_nonneg (mass_pos _).le (Nat.cast_nonneg _))).trans
  linarith only [mul_le_mul_of_nonneg_right m (sq_nonneg (N:ℝ))]

theorem form_price (h : ∀ i, price f D H (z*u i)) (i : Grid N) :
    price f D (N+H+1) (z*form u i) := by
  have a (k : Fin 2) := (h k).natural (Nat.cast_le (α:=ℝ) |>.mpr (i k).isLt.le)
  have e := (a 0).plus (a 1)
  rw [max_self] at e
  rw [form,Fin.sum_univ_two]
  convert e using 1
  push_cast
  ring

theorem complex_factor (x y : ℝ) (i j : ℕ) :
    (↑(jetFactor x y i j) : ℂ) = jetFactor (x:ℂ) (y:ℂ) i j := by
  induction j generalizing i with
  | zero => simp [jetFactor]
  | succ j ih => simp only [jetFactor,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,ih]
end Hermite
end LogMatrix
end FeedbackProof
end
