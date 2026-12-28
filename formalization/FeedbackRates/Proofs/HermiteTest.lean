module

public import FeedbackRates.Proofs.HermiteBlockError

/-!
# Combining the degree, height and analytic rank budgets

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
variable {M Y V : ℝ} (h : Input f D u v z δ A H)

include h
theorem Input.incompatible (d : LinearIndependent ℚ u) (e : LinearIndependent ℚ v)
    (g : comparison x (loss r) (2*J*D) j)
    {F : (Grid N × Fin J) → (Grid N × Fin J) → Block r}
    (p : Cluster.short (unfoldBlocks F) (2*J*D) (2*(A*N^2)+M*(N+H+1)))
    (acts : ∀ i l, acts f (F i l) ((multiplier δ z N J • GridTable u v N J) i l))
    (q : ∀ k, ‖z^(2*J)*f.w k‖ ≤ exp V)
    (w : 0 ≤ σ) (t : K+2*J ≤ n) (y : 4*n < 3*((N*N)*J))
    (b : 0 ≤ B)
    (c : charge x (2*(A*N^2)+M*(N+H+1)) (2*J*D)+1 ≤ B)
    (s : score B ((N*N*J)*(r+1)) ≤ (↑(2*J*D:ℕ):ℝ)+j)
    (l : 2*J*(A*N+J) + exp σ*(A*N^2) - σ*K + (A*N^2+V) ≤
      B-1-accuracy (loss r) (2*J*D) j) : False := by
  have m : multiplier δ z N J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.positive.ne')) (pow_ne_zero _ h.unit)
  have r' : (multiplier δ z N J • GridTable u v N J).rank =
      Fintype.card (Grid N × Fin J) := by
    rw [Kummer.Estimate.scale_eq m,GridTable,full (distinct d _) (distinct e _) le_rfl,
      Fintype.card_prod,Fintype.card_fin]
  rw [← count N,← Fintype.card_fin J,← Fintype.card_prod,Fintype.card_fin] at s
  have a := recover g p c b s acts r' (h.net w t q l)
  have k := a.trans (Nat.mul_le_mul_left 4 ((Kummer.Estimate.scale_le _ _).trans
    (low n _ _ _)))
  rw [Fintype.card_prod,Fintype.card_fin,count] at k
  exact (not_lt_of_ge k) y
end Hermite
end LogMatrix
end FeedbackProof
end
