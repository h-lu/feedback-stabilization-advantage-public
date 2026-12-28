module

public import FeedbackRates.Proofs.TorusGrid

/-!
# Perturbing the direction of differentiation in exponential sums

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

open LogMatrix
variable {H B : ℝ}

theorem freq_close (i : Index D) (α β : ℝ) :
    |frequency α i - frequency β i| ≤ |α-β| * D := by
  rw [freq_index,freq_index,add_sub_add_left_eq_sub,← sub_mul,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (i 1).isLt.le) (abs_nonneg _)

theorem growth (b : 0 < B) (h : |x| ≤ B) (u : exp 1 * B * |y| ≤ H) :
    exp (x*y) ≤ exp H := by
  apply Real.exp_le_exp.mpr
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (h.trans
    (le_mul_of_one_le_left b.le (Real.one_le_exp_iff.mpr zero_le_one))) (abs_nonneg _)) u

theorem difference (b : 1 ≤ B) (k : ℕ) (k1 : (k:ℝ) ≤ exp H)
    (l : B^k ≤ exp H) (u : |x| ≤ B) (v : |y| ≤ B) (e : |x-y| ≤ exp (-(19*H))) :
    |x^k - y^k| ≤ exp (-(17*H)) := by
  have t : max |x| |y| ^ (k-1) ≤ exp H :=
    le_trans (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) (max_le u v) _)
      ((pow_le_pow_right₀ b (Nat.sub_le k 1)).trans l)
  refine (abs_pow_sub_pow_le x y k).trans ?_
  refine (mul_le_mul (mul_le_mul e k1 (by positivity) (by positivity)) t
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem mixed_close (c : Index D → ℝ)
    (num : (Fintype.card (Index D):ℝ) ≤ exp H)
    (d : (D:ℝ) ≤ exp H) (b : 1 ≤ B) (k1 : (k:ℝ) ≤ exp H) (l : B^k ≤ exp H)
    (sc : ∀ i, |c i| ≤ exp H) (a : ∀ i : Index D, |frequency α i| ≤ B)
    (v : ∀ i : Index D, |frequency β i| ≤ B) (u : exp 1 * B * |x| ≤ H)
    (e : |α-β| ≤ exp (-(20*H))) :
    |jet Finset.univ (frequency α) c k x - mixed c α β k x| ≤ exp (-(14*H)) := by
  rw [jet,mixed,← Finset.sum_sub_distrib]
  rw [show -((14:ℝ)*H) = 2*H + (-(17*H)+H) by ring,Real.exp_add,Real.exp_add]
  apply sum_bound num (by positivity)
  intro i
  have r : |frequency α i - frequency β i| ≤ exp (-(19*H)) := by
    refine (freq_close i α β).trans ((mul_le_mul e d (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [← sub_mul,← mul_sub,mul_assoc,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (sc i) (mul_le_mul (difference b _ k1 l (a i) (v i) r)
    (growth (by linarith) (a i) u) (Real.exp_pos _).le (Real.exp_pos _).le)
    (by positivity) (by positivity)

theorem mixed_short (h : 1 ≤ H) (num : (Fintype.card (Index D):ℝ) ≤ exp H)
    (d : (D:ℝ) ≤ exp H) (b : 1 ≤ B) (k1 : (L:ℝ) ≤ exp H) (l : B^L ≤ exp H)
    (a : ∀ i : Index D, |frequency α i| ≤ B) (v : ∀ i : Index D, |frequency β i| ≤ B)
    (e : |α-β| ≤ exp (-(20*H)))
    (gap : 24*(19*H+L+1) < (Fintype.card (Index D):ℝ)) :
    ∃ c : Index D → ℝ, c ≠ 0 ∧ (∀ i, Zval (c i)) ∧
      ∀ x : ℝ, exp 1 * B * |x| ≤ H → ∀ k < L, |mixed c α β k x| ≤ exp (-(13*H)) := by
  let m := ⌈19*H+L⌉₊
  have cards : 24*m*1 < Fintype.card (Index D) := by
    have l : (m:ℝ) < 19*H+L+1 := Nat.ceil_lt_add_one (by positivity)
    exact_mod_cast (show (24:ℝ)*m*1 < Fintype.card (Index D) by linarith)
  have b0 : 0 < B := zero_lt_one.trans_le b
  obtain ⟨c,n,z,s,w⟩ := small h num (by norm_num) cards (frequency α) b0 a
  refine ⟨c,n,z,fun x u k kl => ?_⟩
  have k2 : (k:ℝ) ≤ L := by exact_mod_cast kl.le
  have bl := (pow_le_pow_right₀ b kl.le).trans l
  have t := mixed_close c num d b (k2.trans k1) bl s a v u e
  simp only [Nat.cast_one,one_mul] at w
  have r := vanish_bound num b0 a s w u ((add_le_add le_rfl k2).trans (Nat.le_ceil _))
  have p : |jet Finset.univ (frequency α) c k x| ≤ exp (-(14*H)) := by
    refine r.trans ((mul_le_mul_of_nonneg_left bl (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [abs_sub_comm] at t
  have ab := (abs_add_le _ _).trans (add_le_add t p)
  rw [sub_add_cancel] at ab
  refine ab.trans ?_
  rw [← two_mul,show -((13:ℝ)*H) = H + -(14*H) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp H]) (Real.exp_pos _).le

end Torus
end FeedbackProof
end
