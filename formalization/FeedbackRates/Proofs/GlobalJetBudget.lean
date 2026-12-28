module

public import FeedbackRates.Proofs.GlobalJetDescent

/-!
# Integral lower bounds for the gain of each individual branch

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {o : κ → ℕ} {U : ℕ}


structure Choice (ι : Type) where
  lift : ι → ℤ
  height : ℕ
  order : ℕ
  exponent : ℕ
  bound : ℕ

def Choice.delta (a : Choice ι) (K : ℕ) :=
  Fintype.card ι * K - (a.order + K)*a.bound

def Choice.charge (a : Choice ι) (U : ℕ) := 4^a.exponent * (U + 8*a.height)

def Choice.bonus (a : Choice ι) (U : ℕ) := a.exponent*a.order + U

def Choice.reward (a : Choice ι) (K U : ℕ) :=
  a.delta K * (a.bonus U - a.charge U)

def Choice.plan (a : Choice ι) (b K U : ℕ) (x : ι → ℝ) : Plan ι where
  x := fun i => branch b (x i) (a.lift i)
  T := a.order
  R := U + 8*(a.height:ℝ)
  sigma := a.exponent
  gap := if a.charge U ≤ a.bonus U then a.delta K else 0

variable {a : Choice ι} {x : ι → ℝ}

theorem benefit (a : Choice ι) (K U : ℕ) (x : ι → ℝ) :
    (a.reward K U:ℝ) ≤ (a.plan b K U x).value U := by
  simp only [Choice.reward,Plan.value,Choice.plan]
  split_ifs with e
  · rw [Nat.cast_mul,Nat.cast_sub e]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold Choice.charge Choice.bonus saving
    push_cast
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
      (Patch.two_bounds a.exponent).1 (by positivity))
  rw [Nat.sub_eq_zero_of_le (not_le.mp e).le,mul_zero,Nat.cast_zero,zero_mul]

theorem rank_budget {F : Matrix κ ι ℂ}
    (r : (moments (fun i => branch b (x i) (a.lift i)) F o).rank ≤ a.bound) :
    deficit (a.plan b K U x).x F o a.order K (a.plan b K U x).gap := by
  simp only [Choice.plan,deficit]
  split_ifs
  · refine ⟨by positivity,?_⟩
    rcases le_total (Fintype.card ι*K) ((a.order+K)*a.bound) with e|e
    · left
      rw [Choice.delta,Nat.sub_eq_zero_of_le e,Nat.cast_zero]
    right
    rw [Choice.delta,Nat.cast_sub e]
    push_cast
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r)
      (by positivity))).trans_eq (sub_add_cancel _ _)
  exact ⟨le_rfl,Or.inl rfl⟩

end LogMatrix.GlobalJet
end FeedbackProof
end
