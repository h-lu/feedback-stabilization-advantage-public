module

public import FeedbackRates.Proofs.ContactArrays

/-!
# Unbounded admissible levels for the shrinking disks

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

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


open Spectrum

def level (A : ℝ) (p : 0 < A) (n : ℕ) : Level :=
  ⟨A*n,A*(n:ℝ)^7,by positivity,mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.le_self_pow (by decide : 7 ≠ 0) n) p.le⟩

theorem close (p : 0 < A) (h : 1 ≤ n) :
    Level.adjacent 128 (level A p) n := by
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have v : ((n:ℝ)+1)^7 ≤ 128 * (n:ℝ)^7 :=
    (pow_le_pow_left₀ (by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith) 7).trans_eq
      (by ring)
  have j : (n:ℝ)^7 ≤ ((n:ℝ)+1)^7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  simp only [Level.adjacent,Level.dominated,level,Nat.cast_succ]
  have a := mul_le_mul_of_nonneg_left u p.le
  have x : 0 ≤ A * (n:ℝ)^7 := by positivity
  exact ⟨⟨by linarith,by linarith only [mul_le_mul_of_nonneg_left v p.le]⟩,
    by linarith,by linarith only [x,mul_le_mul_of_nonneg_left j p.le]⟩

theorem good (p : 0 < A) (h : Transcendental ℚ α) :
    ∃ᶠ n in atTop, Level.good 128 (level A p n) α := by
  apply Level.unbounded h (by norm_num)
  · exact ((tendsto_pow_atTop (n:=7) (by decide)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop p
  filter_upwards [eventually_ge_atTop 1] with n v using close p v

theorem accuracy (p : 0 < A) (n : ℕ) :
    A^2 * ((n*side n:ℕ):ℝ) ≤ thin n * Cluster.radius (level A p n) := by
  unfold Cluster.radius level side
  push_cast
  exact le_of_eq (by ring)

theorem sufficient_length (h : 1 ≤ n) : n*side n + order n ≤ high n := by
  rw [high,two_mul,add_mul]
  have a := levels h
  exact Nat.add_le_add_left (a.2.2.1.trans (Nat.le_mul_of_pos_left _ h)) _

end Contact
end LogMatrix.Patch
end FeedbackProof
end
