module

public import FeedbackRates.Proofs.TorusArithmetic

/-!
# A quadratic choice of grid sizes with linear logarithmic cost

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

variable {C R ξ δ U : ℝ} {J : ℕ}

theorem sqrt_size (r : 1 ≤ R) (e : 1 ≤ ξ) :
    ∃ N : ℕ, R ≤ (N:ℝ) ∧ R*ξ ≤ (N:ℝ)^2 ∧ (N:ℝ)^2 ≤ 4*R^2*ξ := by
  have p : 0 < ξ := by linarith
  have h := Real.sq_sqrt p.le
  have m : 1 ≤ Real.sqrt ξ := by nlinarith [Real.sqrt_nonneg ξ]
  have n := one_le_mul_of_one_le_of_one_le r m
  let N := ⌈R*Real.sqrt ξ⌉₊
  have l : R*Real.sqrt ξ ≤ N := Nat.le_ceil _
  have u : (N:ℝ) ≤ 2*(R*Real.sqrt ξ) := by
    exact le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ R*Real.sqrt ξ)).le (by linarith)
  refine ⟨N,(le_mul_of_one_le_right (by linarith) m).trans l,?_,?_⟩
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) l 2)
    rw [mul_pow,h]
    exact mul_le_mul_of_nonneg_right (by nlinarith) p.le
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) u 2).trans
  rw [mul_pow,mul_pow,h]
  exact le_of_eq (by ring)

structure Window (δ R U ξ : ℝ) (D N L : ℕ) (H : ℝ) : Prop where
  size : 2*D < N^2
  jets : 2*D*D < N^2*L
  pos : 1 ≤ H
  dk : 1 ≤ (D:ℝ)
  count : (D:ℝ)^2 ≤ exp H
  order : (L:ℝ) ≤ exp H
  power : (R*D)^L ≤ exp H
  room : 24*(19*H+L+1) < (D:ℝ)^2
  cost : δ^(D*N) ≤ exp H
  lengths : exp 1 * (R*D) * (U*N) ≤ H
  upper : (L:ℝ)*ξ ≤ H

theorem window_of (dp : 0 < δ) (r : 1 ≤ R) (_e : 1 ≤ ξ)
    (c : 2 ≤ C) (c1 : log δ ≤ C) (c2 : exp 1 * R * U ≤ C)
    (j : 504*C < J) (u : 2*J < N)
    (l : 2*J^2 < L) (t : (L:ℝ)*R ≤ N) (b : (L:ℝ)*ξ ≤ (N:ℝ)^2) :
    Window δ R U ξ (J*N) N L (C*J*(N:ℝ)^2) := by
  have n : 1 ≤ N := by omega
  have nr : (1:ℝ) ≤ N := by exact_mod_cast n
  have jr : (1:ℝ) ≤ J := by linarith
  have jp : 0 < J := by exact_mod_cast jr
  have dk := one_le_mul_of_one_le_of_one_le jr nr
  have z : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ nr
  have y := one_le_mul_of_one_le_of_one_le jr z
  have g := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (J:ℝ)*N^2)
  have pos : (1:ℝ) ≤ C*J*(N:ℝ)^2 := by nlinarith
  have ld : (L:ℝ) ≤ C*J*(N:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) L]
  have h := Real.add_one_le_exp (C*J*(N:ℝ)^2)
  refine ⟨?_,?_,pos,by push_cast; exact dk,?_,by linarith,?_,?_,?_,?_,by nlinarith⟩
  · rw [sq,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right u n
  · rw [show 2*(J*N)*(J*N) = N^2*(2*J^2) by ring]
    exact Nat.mul_lt_mul_of_pos_left l (by positivity)
  · push_cast
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    push_cast
    nlinarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < J*N),
      mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) (Nat.cast_nonneg (α:=ℝ) J)]
  · push_cast
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    have v := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < R*(J*N))
    calc
      _ ≤ L*(R*(J*(N:ℝ))) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ) ≤ J*N)]
  · push_cast
    calc
      _ ≤ 504*(C*J*(N:ℝ)^2) := by linarith
      _ < _ := by nlinarith [mul_lt_mul_of_pos_right j (by positivity : 0 < (J:ℝ)*N^2)]
  · rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right c1 (by positivity : 0 ≤ (J:ℝ)*N^2)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ (J:ℝ)*N^2)]

theorem window (dp : 0 < δ) (r : 1 ≤ R) (U : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ξ : ℝ, 1 ≤ ξ → ∃ D N L H,
      Window δ R U ξ D N L H ∧ 20*H ≤ M*ξ := by
  let C := 2 + |log δ| + |exp 1 * R * U|
  have c : 2 ≤ C := by
    unfold C
    linarith [abs_nonneg (log δ),abs_nonneg (exp 1 * R * U)]
  have c1 : log δ ≤ C := by unfold C; linarith [le_abs_self (log δ),abs_nonneg (exp 1 * R * U)]
  have c2 : exp 1 * R * U ≤ C := by unfold C; linarith [le_abs_self (exp 1 * R * U),abs_nonneg (log δ)]
  obtain ⟨J,j⟩ := exists_nat_gt (504*C)
  let L := 2*J^2+1
  let T : ℝ := 2*J+1+L*R
  have a : (0:ℝ) < J := by linarith
  have s : (0:ℝ) ≤ L*R := by positivity
  have t : 1 ≤ T := by unfold T; linarith
  refine ⟨80*(C*J)*T^2,by positivity,fun ξ e => ?_⟩
  obtain ⟨N,p,f,g⟩ := sqrt_size t e
  have u : 2*J < N := by exact_mod_cast (show (2:ℝ)*J < N by unfold T at p; linarith)
  refine ⟨_,_,_,_,window_of (L:=L) dp r e c c1 c2 j u (Nat.lt_succ_self _) ?_ ?_,?_⟩
  · unfold T at p
    linarith
  · apply le_trans _ f
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    unfold T
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) L) r]
  nlinarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ C*J)]

end Torus
end FeedbackProof
end
