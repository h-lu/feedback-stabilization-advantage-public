module

public import FeedbackRates.Proofs.ScaleLog

/-!
# Room to increase the order by a logarithmic factor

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

theorem width (α : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ R ≤ n*n, ∀ j < R,
      length (n^6) R α ^ j ≤ exp ((n:ℝ)^6) := by
  filter_upwards [eventually_ge_atTop 1,dominates 8 (2*(2+|α|))] with n e y R g j h
  have i : 1 ≤ (n:ℝ) := by exact_mod_cast e
  have b : (R:ℝ) ≤ (n:ℝ)^2 := by rw [sq]; exact_mod_cast g
  have l : length (n^6) R α ≤ exp n := by
    refine le_trans ?_ y
    unfold length
    push_cast
    have w : (n:ℝ)^6 ≤ (n:ℝ)^8 := pow_le_pow_right₀ i (by decide)
    have v := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (n:ℝ)^6)
    linarith only [mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 2+|α|),
      mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ 2+|α|)]
  refine (pow_le_pow_left₀ (by unfold length; positivity) l j).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h.le).trans b) (by positivity)).trans
    (by rw [← pow_succ]; exact pow_le_pow_right₀ i (by decide))

theorem half (r : ℕ) : exp ((r:ℝ)/2) ≤ power r := by
  have b : exp (1/2) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
  rw [div_eq_mul_one_div,Real.exp_nat_mul,power,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (Real.exp_pos _).le b r

theorem room (J : ℕ) (b : 0 ≤ B) :
    ∀ᶠ r : ℕ in atTop, ∃ K : ℕ, K+order J r ≤ (power r)^7 ∧
      2*(2*(power r:ℝ)^6)+(power r:ℝ)^6+(1+exp ((r:ℝ)/2))*(((power r)^6:ℕ)*B) +
        (r:ℝ)/16*(power r:ℝ)^7 < (r:ℝ)/2*K := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (16*(5+2*B)))] with r i y
  let n := power r
  have h : 2 ≤ n := Nat.one_lt_two_pow (by omega : r ≠ 0)
  have w : 2*order J r ≤ n^7 := by
    apply le_trans (Nat.mul_le_mul h (order_le J r))
    rw [← mul_assoc,← sq,← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨n^7-order J r,by change n^7-order J r+order J r ≤ n^7; omega,?_⟩
  let K := n^7-order J r
  have l : (n:ℝ)^7 ≤ 2*K := by exact_mod_cast (show n^7 ≤ 2*K by unfold K; omega)
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have p : 1+exp ((r:ℝ)/2) ≤ 2*n := by
    have t : exp ((r:ℝ)/2) ≤ n := half r
    linarith
  have a := mul_le_mul_of_nonneg_right p (show 0 ≤ (n:ℝ)^6*B by positivity)
  have z := mul_lt_mul_of_pos_right y (show 0 < (n:ℝ)^7 by positivity)
  have t := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) r)
  have u : (n:ℝ)^6 ≤ (n:ℝ)^7 := pow_le_pow_right₀ np (by decide)
  change (16*(5+2*B))*(n:ℝ)^7 < r*(n:ℝ)^7 at z
  rw [Nat.cast_pow]
  change 2*(2*(n:ℝ)^6)+(n:ℝ)^6+(1+exp ((r:ℝ)/2))*((n:ℝ)^6*B)+
    (r:ℝ)/16*(n:ℝ)^7 < (r:ℝ)/2*K
  linarith only [a,z,t,u,show 0 ≤ r*(n:ℝ)^7 by positivity]

end Dyadic

end LogMatrix.Patch
end FeedbackProof
end
