module

public import FeedbackRates.Proofs.ClusterTransfer

/-!
# Simultaneous matrix tests at prescribed degree and linear height

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Matrix Level
open Kummer.Estimate (approximates expense)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {r : ℝ} {l : Level} {T : Matrix ι κ ℤ[X]}

def linear (m D j : ℕ) : Level where
  degree := 8*m*D
  height := 8*m*(D+(j:ℝ))
  nonneg := by positivity
  larger := by gcongr; exact le_add_of_nonneg_right (by positivity)

def score (B : ℝ) (n : ℕ) := B+1+log (2*(n+1:ℝ))

theorem score_ge (b : 0 ≤ B) (n : ℕ) : 1 ≤ score B n := by
  have h : 0 ≤ log (2*(n+1:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold score
  linarith

theorem linear_budget {d : ℕ} (i : 0 < m) (p : 0 < D) (b : 0 ≤ B) (v : score B n ≤ D+(d:ℝ)) :
    budget 2 (linear m D d) D n (B+1) ≤ (m:ℝ)⁻¹ * radius (linear m D d) := by
  have e : (1:ℝ) ≤ m := by exact_mod_cast i
  have f : (1:ℝ) ≤ D := by exact_mod_cast p
  have l : (1:ℝ) ≤ (m:ℝ)*D := one_le_mul_of_one_le_of_one_le e f
  simp only [radius,linear,budget]
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < (m:ℝ))]
  have j := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (m:ℝ)*m*D)
  have t := mul_le_mul_of_nonneg_right l (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m)
    ((show (0:ℝ) ≤ 1 by norm_num).trans (score_ge b n)))
  unfold score at *
  linarith only [j,t,show 0 ≤ (m:ℝ)*m*D*(D+(d:ℝ)) by positivity]

theorem times (h : Transcendental ℚ x) (i : 0 < m) (p : 0 < D) :
    ∃ᶠ j in atTop, good 2 (linear m D j) x := by
  apply unbounded (r:=linear m D) h (by norm_num)
  · change Tendsto (fun j : ℕ => 8*(m:ℝ)*(D+(j:ℝ))) atTop atTop
    apply Tendsto.const_mul_atTop (by positivity : 0 < 8*(m:ℝ))
    exact tendsto_atTop_mono (fun j => le_add_of_nonneg_left (Nat.cast_nonneg D)) tendsto_natCast_atTop_atTop
  apply Eventually.of_forall
  intro j
  have p' : 1 ≤ (D:ℝ) := by exact_mod_cast p
  have h' : 0 ≤ (j:ℝ) := by positivity
  simp only [adjacent,dominated,linear,Nat.cast_add,Nat.cast_one]
  have a := mul_le_mul_of_nonneg_left p' (Nat.cast_nonneg (α:=ℝ) m)
  have b := mul_nonneg h' (Nat.cast_nonneg (α:=ℝ) m)
  exact ⟨⟨by linarith [Nat.cast_nonneg (α:=ℝ) m],by linarith⟩,
    ⟨by linarith [Nat.cast_nonneg (α:=ℝ) m],by linarith⟩⟩

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
