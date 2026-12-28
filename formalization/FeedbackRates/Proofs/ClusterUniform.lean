module

public import FeedbackRates.Proofs.ClusterScales

/-!
# One height scale for every matrix size, minor, and test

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

variable {j : ℕ}

def accuracy (m D j : ℕ) : ℝ := 64*(m:ℝ)^2 * D * (D+(j:ℝ))

theorem accuracy_eq (m D j : ℕ) :
    radius (linear m D j) = accuracy m D j := by
  simp only [linear,radius,accuracy]
  ring

def comparison (x : ℝ) (m D j : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (T : Matrix I J ℤ[X]) (H B : ℝ) (n : ℕ) (z : ℂ),
    short T D H → charge x H D ≤ B → 0 ≤ B → score B (value T z).rank ≤ D+(j:ℝ) →
    approximates (value T x) B (accuracy m D j) n →
    (1-(m:ℝ)⁻¹)*(value T z).rank ≤ (n:ℝ)

theorem uniform (h : Transcendental ℚ x) (i : 0 < m) (p : 0 < D) :
    ∃ᶠ j in atTop, comparison x m D j := by
  apply (times h i p).mono
  intro j g I J _ _ T H B n z y c b v a
  rw [← accuracy_eq] at a
  exact simplify (by norm_num) g (by simp only [linear]; positivity)
    b y c a z _ (linear_budget i p b v)

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
