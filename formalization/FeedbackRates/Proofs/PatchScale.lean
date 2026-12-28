module

public import FeedbackRates.Proofs.PatchJet

/-!
# A nondegenerate lattice of frequencies at increasing precision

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

abbrev Cube (n : ℕ) := Fin 4 → Fin (n^6)

def sites (n : ℕ) (i : Cube n) : Cell := fun j => (i j).val

theorem sites.injective (n : ℕ) : Function.Injective (sites n) := by
  intro i k u
  exact funext fun j => Fin.ext (congrFun u j)

theorem sites.small (n : ℕ) (i : Cube n) : box (n^6) (sites n i) :=
  fun j => (i j).isLt.le

theorem cube_size (n : ℕ) : Fintype.card (Cube n) = n^24 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]

theorem dominates (j : ℕ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B*(n:ℝ)^j ≤ exp n := by
  have v := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) j
    (Real.one_lt_exp_iff.mpr zero_lt_one)).const_mul_left B
  filter_upwards [v.def zero_lt_one] with n h
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < exp 1 ^ n),
    ← Real.exp_nat_mul,mul_one] at h
  exact (le_abs_self _).trans h

theorem sites.parameter : ∀ᶠ n : ℕ in atTop,
    (Fintype.card (Cube n):ℝ) ≤ exp ((n:ℝ)^6) ∧
    (n:ℝ)^6*(1+(n:ℝ)^7)^2 ≤ exp n ∧
    24*(n^7)^3*n^2 < Fintype.card (Cube n) := by
  filter_upwards [eventually_ge_atTop 25,dominates 24 1,dominates 20 4] with n h y z
  have i : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [cube_size,Nat.cast_pow]
  refine ⟨?_,?_,?_⟩
  · rw [one_mul] at y
    exact y.trans (Real.exp_le_exp.mpr (le_self_pow₀ i (by decide)))
  · have w : 1+(n:ℝ)^7 ≤ 2*(n:ℝ)^7 := by linarith [one_le_pow₀ (n:=7) i]
    apply le_trans _ z
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) w 2) (by positivity))
    exact le_of_eq (by ring)
  rw [show 24*(n^7)^3*n^2 = 24*n^23 by ring,show n^24 = n*n^23 by ring]
  exact Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega) _)

end LogMatrix.Patch
end FeedbackProof
end
