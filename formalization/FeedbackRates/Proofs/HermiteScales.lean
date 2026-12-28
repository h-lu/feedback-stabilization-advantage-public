module

public import FeedbackRates.Proofs.HermiteTest

/-!
# Good heights along quadratic growth and domination of linear overheads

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

open Spectrum.Level

theorem round_times (h : Transcendental ℚ x) (i : 0 < m) (p : 0 < D) (q : 0 < n) :
    ∃ᶠ N : ℕ in atTop, comparison x m D (n*N*N) := by
  have a : ∃ᶠ N : ℕ in atTop, good 2 (linear m D (n*N*N)) x := by
    refine unbounded (r:=fun N => linear m D (n*N*N)) h (by norm_num) ?_ ?_
    · change Tendsto (fun N : ℕ => 8*(m:ℝ)*(D+((n*N*N:ℕ):ℝ))) atTop atTop
      apply Tendsto.const_mul_atTop (by positivity : 0 < 8*(m:ℝ))
      refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 1] with N k
      have r : N ≤ n*N*N := le_mul_of_one_le_left' (Nat.mul_pos q k)
      exact (Nat.cast_le.mpr r).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    filter_upwards [eventually_ge_atTop 3] with N k
    have c : 3 ≤ (N:ℝ) := by exact_mod_cast k
    have a : ((N:ℝ)+1)^2 ≤ 2*(N:ℝ)^2 := by nlinarith
    simp only [adjacent,dominated,linear,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have b := mul_le_mul_of_nonneg_left a (show 0 ≤ (m:ℝ)*n by positivity)
    have g : (N:ℝ)^2 ≤ 2*((N:ℝ)+1)^2 := by nlinarith
    have e := mul_le_mul_of_nonneg_left g (show 0 ≤ (m:ℝ)*n by positivity)
    have r : 0 ≤ (m:ℝ)*D := by positivity
    exact ⟨⟨by linarith only [r],by linarith only [r,b]⟩,
      ⟨by linarith only [r],by linarith only [r,e]⟩⟩
  apply a.mono
  intro N g I J _ _ T H B k z y c b v w
  rw [← accuracy_eq] at w
  exact simplify (by norm_num) g (by simp only [linear]; positivity)
    b y c w z _ (linear_budget i p b v)

theorem eventually_room (A B : ℝ) :
    ∀ᶠ N : ℕ in atTop, A*N+B ≤ (N:ℝ)^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with N a b
  nlinarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) N)]
end Hermite
end LogMatrix
end FeedbackProof
end
