module

public import FeedbackRates.Proofs.PatchScale

/-!
# A sequence of small integral relations independent of the endpoints

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

open Polynomial
variable {p : ι → ℤ[X]} {α M σ D : ℝ} {j : ℕ}

def valid (n : ℕ) (c : Cube n → ℝ) := relation (sites n) (n^7) (2*(n:ℝ)^6) c

theorem small_supply : ∀ᶠ n : ℕ in atTop, ∃ c, relation (sites n) (n^7) ((n:ℝ)^6) c := by
  filter_upwards [sites.parameter,eventually_ge_atTop 1] with n g b
  have y : 1 ≤ (n:ℝ) := by exact_mod_cast b
  exact relation.choose (sites.small n) (one_le_pow₀ y) g.1 (Nat.cast_nonneg n)
    (L:=n^2) (by push_cast; exact le_of_eq (by ring)) (by push_cast; exact one_le_pow₀ y)
    (by push_cast; exact g.2.1) g.2.2

theorem supply : ∀ᶠ n : ℕ in atTop, ∃ c, valid n c := by
  filter_upwards [small_supply] with n h
  obtain ⟨c,k,z,l,r⟩ := h
  exact ⟨c,k,z,fun i => (l i).trans
    (Real.exp_le_exp.mpr (by linarith [show 0 ≤ (n:ℝ)^6 by positivity])),r⟩

theorem eventually_length (R : ℕ) (α : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j < R, length (n^6) R α ^ j ≤ exp ((n:ℝ)^6) := by
  let u : ℝ := (1+R)*(2+|α|)
  have v : 1 ≤ u := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (by linarith [abs_nonneg α])
  filter_upwards [eventually_ge_atTop 1,dominates (6*R) (u^R)] with n b y j h
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast b
  have e : length (n^6) R α = u * (n:ℝ)^6 := by unfold length u; push_cast; ring
  rw [e]
  refine (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le v (one_le_pow₀ l)) h.le).trans ?_
  rw [mul_pow,← pow_mul]
  exact y.trans (Real.exp_le_exp.mpr (le_self_pow₀ l (by decide)))

theorem eventually_room (R : ℕ) (M B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, K+R ≤ n^7 ∧
      room K (n^6) M (2*(n:ℝ)^6) ((n:ℝ)^6) B 1 := by
  let d := 5+(1+exp 1)*B+M*(5+2*B)
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (|M+R|+d))]
    with n h b y
  have i : 1 ≤ (n:ℝ) := by exact_mod_cast b
  have w : R ≤ n^7 := h.trans (Nat.le_self_pow (by decide) _)
  refine ⟨n^7 - R,by omega,?_⟩
  have z := mul_lt_mul_of_pos_right y (show 0 < (n:ℝ)^6 by positivity)
  have t : M + R ≤ |M+R| * (n:ℝ)^6 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ i))
  rw [room,Nat.cast_sub w]
  push_cast
  change (|M+R|+d)*(n:ℝ)^6 < n*(n:ℝ)^6 at z
  unfold d at z
  linarith

end LogMatrix.Patch
end FeedbackProof
end
