module

public import FeedbackRates.Proofs.ScaleDyadic

/-!
# Uniform exponential lower bounds on the dyadic sequence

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

open Spectrum
variable {L : ℕ} {A : ℝ}

open Spectrum.Level
namespace Dyadic
variable {J r : ℕ}

theorem allowed_degree (J r : ℕ) :
    (order J r:ℝ) ≤ ((r:ℝ)*power r)/J := by
  unfold order
  exact Nat.cast_div_le.trans_eq (by rw [Nat.cast_mul])

theorem allowed_height {p : ℤ[X]} (J r : ℕ)
    (v : p.natDegree ≤ order J r) (b : bounded p (exp (B*(power r:ℝ)^6))) (e : p ≠ 0) :
    Spectrum.height p ≤ (1+B)*(power r:ℝ)^6 := by
  have w : 1 ≤ (power r:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (less r)
  have a : (p.natDegree:ℝ) ≤ (power r:ℝ)^2 := by
    rw [sq]
    exact_mod_cast v.trans (order_le J r)
  rw [add_mul,one_mul]
  exact (height_bound e b).trans (add_le_add (a.trans (pow_le_pow_right₀ w (by decide : 2 ≤ 6))) le_rfl)

theorem price_le {r : ℕ} (a : 1 ≤ B) (b : 3072*B ≤ (J:ℝ)) :
    3*64*(level J B a r).degree*(level J B a r).height ≤
      (r:ℝ)/16*(power r:ℝ)^7 := by
  have jp : 0 < (J:ℝ) := by linarith
  change 3*64*((r* (power r:ℝ))/J)*(B*(power r:ℝ)^6) ≤ _
  rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ jp]
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (r:ℝ)*(power r:ℝ)^7)]

theorem frequent (k : Transcendental ℚ α) (y : 0 ≤ B) (e : 3072*(1+B) ≤ (J:ℝ)) :
    ∃ᶠ r : ℕ in atTop,
      controlled α (order J r) (B*(power r:ℝ)^6) ((r:ℝ)/16*(power r:ℝ)^7) := by
  have b : 1 ≤ 1+B := le_add_of_nonneg_right y
  let s := level J (1+B) b
  have u : Tendsto (fun r => (s r).height) atTop atTop :=
    ((tendsto_pow_atTop (n:=6) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp grow)).const_mul_atTop
        (by positivity : 0 < 1+B)
  have v := unbounded k (by norm_num : (1:ℝ) ≤ 64) u
    ((eventually_ge_atTop 1).mono fun n h => neighborhood _ _ n h)
  refine v.mono ?_
  intro r g p n d h
  have a : (s r).accepts p := ⟨(Nat.cast_le.mpr d).trans (allowed_degree J r),
    allowed_height J r d h n⟩
  refine le_trans ?_ (g.uniform (by norm_num) n a)
  exact Real.exp_le_exp.mpr (neg_le_neg (price_le b e))

end Dyadic

end LogMatrix.Patch
end FeedbackProof
end
