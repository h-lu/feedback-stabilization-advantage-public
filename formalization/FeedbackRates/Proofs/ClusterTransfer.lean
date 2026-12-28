module

public import FeedbackRates.Proofs.ClusterChange
public import FeedbackRates.Proofs.ClusterDiskRank

/-!
# Comparing approximate rank at a transcendental point and exact rank everywhere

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

def short (T : Matrix ι κ ℤ[X]) (D : ℕ) (H : ℝ) :=
  (∀ i j, (T i j).natDegree ≤ D) ∧ ∀ i j, bounded (T i j) (exp H)

omit [Fintype ι] in
theorem short.nearby (v : short T D H) (k : 0 ≤ K)
    (b : charge x H D ≤ B) (u : ‖w-x‖ ≤ exp (-K))
    (a : approximates (value T x) B K n) :
    approximates (value T w) (B+1) K n := by
  obtain ⟨X,E,e,g,h,r⟩ := a
  refine ⟨X,E+(value T w-value T x),by rw [← add_assoc,← e]; abel,g,
    fun i j => (h _ _).trans (Real.exp_le_exp.mpr (by linarith)),fun i j => ?_⟩
  have q : ‖w-x‖ ≤ 1 := u.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr k))
  have t := change_bound (v.2 i j) (v.1 i j) q
  rw [Matrix.add_apply,Matrix.sub_apply,value_apply,value_apply]
  apply (norm_add_le _ _).trans
  have m := t.trans (mul_le_mul (Real.exp_le_exp.mpr b) u (norm_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add,← sub_eq_add_neg] at m
  rw [add_sub_right_comm,Real.exp_add]
  linarith only [add_le_add (r i j) m, mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
    (Real.exp_pos (B-K)).le]

theorem at_center (u : 2 ≤ r) (g : good r l x) (k : 0 < l.degree) (b : 0 ≤ B)
    (h : short T D H) (c : charge x H D ≤ B) (a : approximates (value T x) B (radius l) n)
    (z : ℂ) :
    ((value T z).rank - (n:ℝ))*radius l ≤
      (value T z).rank * budget r l D (value T z).rank (B+1) := by
  refine rank_on_disk u g k (by positivity) h.1 ?_
    (fun _ p => h.nearby (radius_pos k).le c p a) z
  intro w l i j
  rw [value_apply]
  exact (entry (h.2 _ _) (h.1 _ _) l x).trans (Real.exp_le_exp.mpr (by linarith))

theorem simplify (u : 2 ≤ r) (g : good r l x) (k : 0 < l.degree) (b : 0 ≤ B)
    (h : short T D H) (c : charge x H D ≤ B) (a : approximates (value T x) B (radius l) n)
    (z : ℂ) (δ : ℝ) (e : budget r l D (value T z).rank (B+1) ≤ δ*radius l) :
    (1-δ)*(value T z).rank ≤ (n:ℝ) := by
  have t := (at_center u g k b h c a z).trans
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (radius_pos k)
  linarith only [t]

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
