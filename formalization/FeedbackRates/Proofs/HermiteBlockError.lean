module

public import FeedbackRates.Proofs.HermiteBlockGrid

/-!
# Approximating one simultaneous eigenvector of each polynomial block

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

theorem clipping (f : Frame r x) (z : ℂ) (J : ℕ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ k, ‖z^(2*J) * f.w k‖ ≤ exp V := by
  let V := ∑ k, ‖z^(2*J) * f.w k‖
  refine ⟨V,by unfold V; positivity,fun k => ?_⟩
  have p : ‖z^(2*J) * f.w k‖ ≤ V :=
    Finset.single_le_sum (f:=fun i => ‖z^(2*J) * f.w i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)
  linarith [Real.add_one_le_exp V]

include h
theorem Input.net (w : 0 ≤ σ) (d : K+2*J ≤ n) (q : ∀ k, ‖z^(2*J)*f.w k‖ ≤ exp V)
    (b : 2*J*(A*N+J) + exp σ*(A*N^2) - σ*K + (A*N^2+V) ≤ B-1-Y)
    (i j : Grid N × Fin J) (k : Fiber r) :
    ‖((multiplier δ z N J • GridTable u v N J) i j -
      (multiplier δ z N J • GridCut u v N J n) i j) * f.w k‖ ≤ exp (B-1-Y) := by
  have a : 0 < A := zero_lt_one.trans_le h.size
  have t (s : Fin 2 → ℝ) (g : mass s ≤ A) (i : Grid N) :
      |form s i|+J ≤ exp (A*N+J) := by
    have r := (LogMatrix.radius i s).trans
      (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg N))
    linarith only [r,Real.add_one_le_exp (A*N+J)]
  have e := error_bound w (fun i => (le_add_of_nonneg_right (Nat.cast_nonneg J)).trans
    (t v h.mass_right i)) (t u h.mass_left) (by positivity) d
    (fun i j => ((h.money N).2 i j).1) i j
  have r := mul_le_mul (h.money N).1 (q k) (norm_nonneg _) (Real.exp_pos _).le
  have p := (mul_le_mul e r (by have := h.positive; positivity) (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add] at p
  apply le_trans _ (Real.exp_le_exp.mpr b)
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,
    multiplier,show ∀ w : ℂ, (δ:ℂ)^(N*N)*z^(2*J)*w*f.w k =
      w*((δ:ℂ)^(N*N)*(z^(2*J)*f.w k)) from fun _ => by ring,norm_mul,
    norm_mul ((δ:ℂ)^(N*N)),norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.positive]
  exact p
end Hermite
end LogMatrix
end FeedbackProof
end
