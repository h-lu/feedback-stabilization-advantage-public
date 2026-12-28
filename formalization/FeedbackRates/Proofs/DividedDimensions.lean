module

public import FeedbackRates.Proofs.DividedSelection

/-!
# Choosing the integer parameters for a fixed ratio of depths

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

namespace Divided
variable {p G D : ℕ}

open Real (sqrt)
variable {g C : ℕ}

abbrev Grid (T : ℕ) := Fin 4 → Fin T

def cells (T : ℕ) (i : Grid T) : Cell := fun d => (i d).val

theorem count (T : ℕ) : Fintype.card (Grid T) = T^4 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem covers (T : ℕ) (i : Grid T) : box T (cells T i) := fun d => (i d).isLt.le

theorem volume (T : ℕ) : (Fintype.card (Grid T):ℝ) ≤ exp (4*T) := by
  rw [count,Nat.cast_pow,show 4*(T:ℝ)=(↑(4:ℕ):ℝ)*T by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp T]) 4

theorem price (q : 0 < g) (c : 0 < C) (s : T = g^2*n) :
    5*(T:ℝ)+(((2*C*T:ℕ):ℝ)+(↑(2*C*n:ℕ):ℝ))*(8*√((↑(g^2:ℕ):ℝ)+1)+8)
      ≤ (↑(64*C*g:ℕ):ℝ)*(4*T) := by
  have a : 1 ≤ (g:ℝ) := by exact_mod_cast q
  have b : 1 ≤ (C:ℝ) := by exact_mod_cast c
  have h : (n:ℝ) ≤ T := by
    exact_mod_cast (s ▸ Nat.le_mul_of_pos_left n (show 0 < g^2 by positivity) : n ≤ T)
  have x : √((g:ℝ)^2+1) ≤ 2*g := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  push_cast
  have y : 8*√((g:ℝ)^2+1)+8 ≤ 24*g := by linarith
  have z : 2*(C:ℝ)*T+2*C*n ≤ 4*C*T := by
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) C)]
  have l := mul_le_mul z y (by positivity) (by positivity)
  have w := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le b a)
    (Nat.cast_nonneg (α:=ℝ) T)
  linarith only [l,w]

theorem spare (h : 24576*C^5 < g) (z : 0 < n) (s : T = g^2*n) :
    24*(2*C*n*((2*C*T)*(2*C*T*(2*C*T))))*(64*C*g) < Fintype.card (Grid T) := by
  rw [count,s]
  have q : 0 < g := by omega
  convert Nat.mul_lt_mul_of_pos_right h (show 0 < g^7*n^4 by positivity) using 1 <;> ring

theorem select (h : 24576*C^5 < g) (c : 0 < C) (z : 0 < n) (s : T = g^2*n) :
    ∃ a : Grid T → ℤ, a ≠ 0 ∧ (∀ i, |(a i:ℝ)| ≤ exp (4*T)) ∧
      below (cells T) (fun i => (a i:ℝ)) (g^2) (2*C*T) := by
  have p : 0 < g := by omega
  have e : 0 < T := by rw [s]; positivity
  have l : 1 ≤ 4*(T:ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*T)
  obtain ⟨a,u,v,y⟩ := obtain_near (covers T) l (volume T)
    (by positivity : 0 < 64*C*g) (spare h z s) (price p c s)
  exact ⟨a,u,v,exact_region (by positivity) (covers T) y le_rfl
    (by rw [s]; exact le_of_eq (by ring))⟩
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
