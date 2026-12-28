module

public import FeedbackRates.Proofs.BandVariance

/-!
# Simultaneous polynomial comparison over arbitrary finite products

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] {a : ι → ℤ} {s : Finset X} {w : X → ι → ℤ}

variable {Δ : Type} [Fintype X] [Fintype Δ] [DecidableEq Δ] {N P : ℕ} {b : X → ι → ℤ}

variable [DecidableEq X]

def tails (b : X → ι → ℤ) (D n : ℕ) :=
  Finset.univ.biUnion (tail (Δ:=Δ) b D n)

theorem outside {x : Δ → X} (h : x ∉ tails b D n) :
    short n D (total b x) := by
  intro i
  exact le_of_not_gt fun a =>
    h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩)

theorem size (p : 0 < n) (u : 0 < P) (h : balanced n P b) :
    (tails (Δ:=Δ) b (N*P) n).card * N^2 ≤
      Fintype.card ι * (Fintype.card (Δ → X) * Fintype.card Δ) := by
  apply (Nat.mul_le_mul_right (N^2) (Finset.card_biUnion_le)).trans
  rw [Finset.sum_mul]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tail_size (Δ:=Δ) (N:=N) p u h i))

theorem scaled_size (p : 0 < n) (u : 0 < P) (h : balanced n P b)
    (v : 0 < N) (a : Fintype.card Δ ≤ N^2) (pm : 0 < m) :
    ((tails (Δ:=Δ) b (m*N*P) n).card:ℝ) ≤
      Fintype.card ι * (Fintype.card (Δ → X):ℝ) / (m:ℝ)^2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  suffices k : (tails (Δ:=Δ) b (m*N*P) n).card * m^2 ≤
      Fintype.card ι * Fintype.card (Δ → X) by exact_mod_cast k
  have t := size (Δ:=Δ) (N:=m*N) p u h
  rw [mul_pow,← mul_assoc] at t
  apply le_of_mul_le_mul_right _ (pow_pos v 2)
  rw [mul_assoc (Fintype.card ι)]
  exact t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))

omit [DecidableEq X] [DecidableEq Δ] [Fintype X] in
theorem aggregate (b : X → ι → ℤ) (x : Δ → X) (t : ι → ℝ) (n : ℕ) :
    value n t (total b x) = ∑ i, value n t (b (x i)) := by
  simp only [value,total,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq X] [DecidableEq Δ] [Fintype X] in
theorem multiply (b : X → ι → ℤ) (x : Δ → X) (e : ∀ i, r i ≠ 0) :
    sampled r (total b) x = ∏ i, powers r (b (x i)) := by
  simp only [sampled,total,powers]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  classical
  generalize (Finset.univ : Finset Δ) = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h,zpow_add₀ (e i),ih]

end Band

end Kummer
end FeedbackProof
end
