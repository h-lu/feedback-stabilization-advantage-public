module

public import FeedbackRates.Proofs.ClusterSample

/-!
# Finite readings of the two coordinate displacements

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

open Kummer.Estimate (trunc scale_le trunc_bound trunc_tail)
open Kummer.Clock (rank_sum)
variable {u : ι → ℝ} {v : κ → ℝ} {W : Matrix ι κ ℂ} {R σ Y : ℝ} {j : ℕ}

open Patch LogTest
variable {q : Query} {t : Fin 4 → ℝ} {a : ι → Cell} {b : κ → Cell}
variable {F : Matrix ι κ ℤ[X]} {L : ℕ} {U : ℝ}

def coord (i j : Fin 4) (w : Cell) (x : ℝ) := (w i:ℝ)+w j*x

def coordPoly (i j : Fin 4) (w : Cell) := formPoly (w i) (w j) 1

def moved (F : Matrix ι κ ℤ[X]) (a : ι → Cell) (b : κ → Cell) (r s : Fin 4) :=
  Matrix.of fun i j => (coordPoly r s (a i)-coordPoly r s (b j)) * F i j

omit [Fintype ι] [Fintype κ] in
theorem reads (F : Matrix ι κ ℤ[X]) (a : ι → Cell) (b : κ → Cell) (r s : Fin 4) (x : ℝ) :
    value (moved F a b r s) x = act (value F x)
      (fun i => coord r s (a i) x) (fun j => coord r s (b j) x) := by
  ext i j
  simp [value,moved,coordPoly,formPoly,coord,act]

omit [Fintype ι] [Fintype κ] in
theorem moved_degree (f : short F D H) (a : ι → Cell) (b : κ → Cell)
    (r s : Fin 4) (i : ι) (j : κ) :
    (moved F a b r s i j).natDegree ≤ D + 1 := by
  rw [moved,of_apply,add_comm]
  refine (natDegree_mul_le).trans (Nat.add_le_add (natDegree_sub_le _ _ |>.trans ?_) (f.1 _ _))
  exact max_le (formPoly.degree _ _ _) (formPoly.degree _ _ _)

omit [Fintype ι] in
theorem cost_eq (F : Matrix ι κ ℤ[X]) (a : ι → Cell) (b : κ → Cell) (x : ℝ) :
    cost F a b x = (value (moved F a b 0 1) x).rank + (value (moved F a b 2 3) x).rank := by
  rw [reads,reads]
  rfl

theorem cost_sample (f : short F D H) (a : ι → Cell) (b : κ → Cell) (x : ℝ) :
    ∃ k : ℕ, k ≤ 2*(Fintype.card κ*(D+1)) ∧ cost F a b x ≤ cost F a b k := by
  obtain ⟨k,u,p⟩ := sample (moved_degree f a b 0 1) (moved_degree f a b 2 3) x
  exact ⟨k,u,by rw [cost_eq,cost_eq]; simpa only [Complex.ofReal_natCast] using p⟩

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
