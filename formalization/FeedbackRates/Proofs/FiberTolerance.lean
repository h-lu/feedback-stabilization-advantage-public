module

public import FeedbackRates.Proofs.FiberPrices

/-!
# Rank loss and precision at a fixed size

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

variable {M N : Matrix (Fin n) (Fin n) ℂ} {Z W : Matrix (Fin n) (Fin n) A}

abbrev Sq (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R

/-- An approximation of rank at most εn with entrywise error at most exp(-Bn). -/
def atCost (B ε : ℝ) (M : Sq ℂ n) :=
  ∃ k : ℕ, (k:ℝ) ≤ ε*n ∧ small M k (exp (-(B*n)))

theorem atCost.mono (v : atCost B ε M) (b : Y ≤ B) (e : ε ≤ δ) :
    atCost Y δ M := by
  obtain ⟨k,l,w⟩ := v
  exact ⟨k,l.trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)),
    w.mono le_rfl (Real.exp_le_exp.mpr (by gcongr))⟩

theorem atCost.neg (v : atCost B ε M) : atCost B ε (-M) := by
  obtain ⟨k,l,w⟩ := v
  exact ⟨k,l,w.neg⟩

theorem half_precision (p : 0 < n) (B : ℝ) :
    exp (-((B+1)*n)) + exp (-((B+1)*n)) ≤ exp (-(B*n)) := by
  have a : -(B*n) = (n:ℝ) + -((B+1)*n) := by ring
  rw [a,Real.exp_add,← two_mul]
  exact mul_le_mul_of_nonneg_right (one_extra p) (by positivity)

theorem atCost.add (p : 0 < n) (v : atCost (B+1) ε M) (u : atCost (B+1) δ N) :
    atCost B (ε+δ) (M+N) := by
  obtain ⟨i,a,b⟩ := v
  obtain ⟨j,c,d⟩ := u
  refine ⟨i+j,?_,(b.add d).mono le_rfl (half_precision p B)⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add a c

theorem atCost.sub (p : 0 < n) (v : atCost (B+1) ε M) (u : atCost (B+1) δ N) :
    atCost B (ε+δ) (M-N) := by
  rw [sub_eq_add_neg]
  exact v.add p u.neg

theorem times_precision (n : ℕ) (B K : ℝ) :
    n*(exp (K*n)*exp (-((B+K+1)*n))) ≤ exp (-(B*n)) := by
  rw [← neg_mul,← neg_mul]
  exact (times_bound n _ _).trans_eq (by ring_nf)

theorem atCost.mul_left (v : atCost (B+K+1) ε M) (w : limitOn N (exp (K*n))) :
    atCost B ε (N*M) := by
  obtain ⟨k,l,w₁⟩ := v
  exact ⟨k,l,(w₁.mul_left w (by positivity)).mono le_rfl (times_precision n B K)⟩

theorem atCost.mul_right (v : atCost (B+K+1) ε M) (w : limitOn N (exp (K*n))) :
    atCost B ε (M*N) := by
  obtain ⟨k,l,w₁⟩ := v
  exact ⟨k,l,(w₁.mul_right w (by positivity)).mono le_rfl (times_precision n B K)⟩

theorem atCost.of_rank (v : (M.rank:ℝ) ≤ ε*n) : atCost B ε M :=
  ⟨M.rank,v,_,le_rfl,fun i j => by simpa using (Real.exp_pos (-(B*n))).le⟩

theorem atCost.zero (e : 0 ≤ ε) : atCost B ε (0 : Sq ℂ n) :=
  atCost.of_rank (by simp; positivity)

theorem atCost.double {q : Sq ℂ n} (p : 0 < n) (v : atCost (B+1) ε M)
    (u : atCost (B+1) δ (q-M)) : atCost B (ε+δ) q := by
  simpa only [add_sub_cancel] using v.add p u

end Transfer
end Kummer
end FeedbackProof
end
