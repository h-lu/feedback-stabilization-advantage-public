module

public import FeedbackRates.Proofs.OrbitDiskVariation

/-!
# Weighted rank losses at the transcendental parameter

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}

variable [Fintype ι] [Fintype κ] {T : Matrix ι κ A[X]}

open Cluster

omit [Fintype ι] in
theorem move (a : controlled T D H) (u : ‖w-x‖ ≤ exp (-K)) (k : 0 ≤ K)
    (b : charge x H D ≤ B) (t : approximates (view T g x) B K n) :
    approximates (view T g w) (B+1) K n := by
  obtain ⟨X,E,e,l,y,d⟩ := t
  refine ⟨X,E+(view T g w-view T g x),by rw [← add_assoc,← e]; abel,l,
    fun i j => (y _ _).trans (Real.exp_le_exp.mpr (by linarith)),fun i j => ?_⟩
  rw [Matrix.add_apply]
  apply (norm_add_le _ _).trans
  have s := a.close g u k b i j
  rw [add_sub_right_comm,Real.exp_add]
  linarith only [add_le_add (d i j) s, mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
    (Real.exp_pos (B-K)).le]

variable [Fintype τ]

theorem at_center (u : 2 ≤ r) (h : Level.good r l x) (k : 0 < l.degree)
    (a : controlled T D H) (b : charge x H D ≤ B)
    (s : τ → G) (f : G) (z : ℂ) :
    let N := (view T f z).rank
    ∃ g : G, ∀ (o : τ → ℕ) (K : τ → ℝ), (∀ i, 0 ≤ K i) →
      (∀ i, K i ≤ Cluster.radius l) → test T s g x B o K →
      ∑ i, ↑(N-o i)*K i ≤ Fintype.card τ * N * Cluster.budget r l D N (B+1) := by
  have y (g w) (d : ‖w‖ ≤ 1) : Estimate.bounded (view T g w) (B+1) := by
    have v := a.local_bound g
      (d.trans (Real.one_le_exp_iff.mpr (abs_nonneg x)))
    exact fun i j => (v i j).trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨g,w,w',m⟩ := on_disk u h k a.1 a.2.1 y s f z
  refine ⟨g,fun o K v j q => m o K v fun i => ?_⟩
  exact move a (w'.trans (Real.exp_le_exp.mpr (neg_le_neg (j i)))) (v i) b (q i)

def valid (x : ℝ) (m D j : ℕ) :=
  ∀ {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (T : Matrix ι κ A[X]) (H B : ℝ) (s : τ → G) (f : G) (z : ℂ),
    let N := (view T f z).rank
    controlled T D H → charge x H D ≤ B → 0 ≤ B → score B N ≤ D+(j:ℝ) →
    ∃ g : G, ∀ (o : τ → ℕ) (K : τ → ℝ), (∀ i, 0 ≤ K i) →
      (∀ i, K i ≤ accuracy m D j) → test T s g x B o K →
      ∑ i, ↑(N-o i)*K i ≤ Fintype.card τ * N * ((m:ℝ)⁻¹ * accuracy m D j)

theorem uniform (a : Transcendental ℚ x) (p : 0 < m) (q : 0 < D) :
    ∃ᶠ j in atTop, valid x m D j := by
  apply (times a p q).mono
  intro j l ι κ τ _ _ _ T H B s f z N h b v y
  obtain ⟨g,c⟩ := at_center (by norm_num) l (by simp only [linear]; positivity) h b s f z
  refine ⟨g,fun o K k h' t => ?_⟩
  rw [← accuracy_eq] at h' ⊢
  exact (c o K k h' t).trans (mul_le_mul_of_nonneg_left
    (linear_budget p q v y) (by positivity))
end Kummer.OrbitDisk
end FeedbackProof
end
