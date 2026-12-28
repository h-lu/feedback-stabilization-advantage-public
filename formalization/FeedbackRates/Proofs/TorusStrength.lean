module

public import FeedbackRates.Proofs.TorusConjugates

/-!
# Choosing the analytic accuracy in terms of the degree of the approximant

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

variable {δ R U ξ Z : ℝ} {J : ℕ}
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
variable {φ : K →ₐ[ℚ] ℝ} {b : ℕ} {z : K}

theorem strengthened (h : 1 ≤ H) (num : (Fintype.card (Index D):ℝ) ≤ exp H)
    (d : (D:ℝ) ≤ exp H) (b : 1 ≤ B) (k1 : (L:ℝ) ≤ exp H) (l : B^L ≤ exp H)
    (a : ∀ i : Index D, |frequency α i| ≤ B) (v : ∀ i : Index D, |frequency β i| ≤ B)
    (j : 1 ≤ (J:ℝ)) (e : |α-β| ≤ exp (-(20*(J*H))))
    (gap : 24*(19*(J*H)+L+1)*J < (Fintype.card (Index D):ℝ)) :
    ∃ c : Index D → ℝ, c ≠ 0 ∧ (∀ i, Zval (c i)) ∧ (∀ i, |c i| ≤ exp H) ∧
      ∀ x : ℝ, exp 1 * B * |x| ≤ H → ∀ k < L, |mixed c α β k x| ≤ exp (-(13*(J*H))) := by
  let m := ⌈19*(J*H)+L⌉₊
  have cards : 24*m*J < Fintype.card (Index D) := by
    have l : (m:ℝ) < 19*(J*H)+L+1 := Nat.ceil_lt_add_one (by positivity)
    exact_mod_cast (show (24:ℝ)*m*J < Fintype.card (Index D) by nlinarith)
  have b0 : 0 < B := zero_lt_one.trans_le b
  have hj := le_mul_of_one_le_left (zero_le_one.trans h) j
  have hx := Real.exp_le_exp.mpr hj
  obtain ⟨c,n,z,s,w⟩ := small h num j cards (frequency α) b0 a
  refine ⟨c,n,z,s,fun x u k kl => ?_⟩
  have k2 : (k:ℝ) ≤ L := by exact_mod_cast kl.le
  have bl := ((pow_le_pow_right₀ b kl.le).trans l).trans hx
  have t := mixed_close c (num.trans hx) (d.trans hx) b ((k2.trans k1).trans hx) bl
    (fun i => (s i).trans hx) a v (u.trans hj) e
  have r := vanish_bound (num.trans hx) b0 a (fun i => (s i).trans hx) w (u.trans hj)
    ((add_le_add le_rfl k2).trans (Nat.le_ceil _))
  have p : |jet Finset.univ (frequency α) c k x| ≤ exp (-(14*(J*H))) := by
    refine r.trans ((mul_le_mul_of_nonneg_left bl (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [abs_sub_comm] at t
  have ab := (abs_add_le _ _).trans (add_le_add t p)
  rw [sub_add_cancel] at ab
  refine ab.trans ?_
  rw [← two_mul,show -((13:ℝ)*(J*H)) = J*H + -(14*(J*H)) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (J*H)]) (Real.exp_pos _).le

theorem wide_window (dp : 0 < δ) (r : 2 ≤ R) (U : ℝ) (J : ℕ) (j1 : 1 ≤ (J:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ ξ : ℝ, 1 ≤ ξ → ∃ D N L H,
      Window δ R U ξ D N L H ∧ 20*(J*H) ≤ M*ξ ∧ 24*(19*(J*H)+L+1)*J < (D:ℝ)^2 := by
  let C := 2 + |log δ| + |exp 1 * R * U|
  have c : 2 ≤ C := by
    unfold C
    linarith [abs_nonneg (log δ),abs_nonneg (exp 1 * R * U)]
  have c1 : log δ ≤ C := by unfold C; linarith [le_abs_self (log δ),abs_nonneg (exp 1 * R * U)]
  have c2 : exp 1 * R * U ≤ C := by unfold C; linarith [le_abs_self (exp 1 * R * U),abs_nonneg (log δ)]
  have c0 : 0 < C := by linarith
  obtain ⟨I,i⟩ := exists_nat_gt (504*C*(J:ℝ)^2)
  have i0 : 504*C < I := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ j1)) i
  let L := 2*I^2+1
  let T : ℝ := 2*I+1+L*R
  have a : (1:ℝ) ≤ I := by linarith
  have s : (0:ℝ) ≤ L*R := by positivity
  have t : 1 ≤ T := by unfold T; linarith
  refine ⟨80*J*(C*I)*T^2,by positivity,fun ξ e => ?_⟩
  obtain ⟨N,p,f,g⟩ := sqrt_size t e
  have u : 2*I < N := by exact_mod_cast (show (2:ℝ)*I < N by unfold T at p; linarith)
  have n : (1:ℝ) ≤ N := t.trans p
  have l : (L:ℝ)*R ≤ N := by unfold T at p; linarith
  have L0 : (L:ℝ) ≤ T := by
    unfold T
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) L) (show 1 ≤ R by linarith)]
  refine ⟨_,_,_,_,window_of (L:=L) dp (by linarith : 1 ≤ R) e c c1 c2 i0 u
    (Nat.lt_succ_self _) l ((mul_le_mul_of_nonneg_right L0 (by linarith)).trans f),?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (J:ℝ)*C*I)]
  push_cast
  have jn : (N:ℝ) ≤ J*(C*I*(N:ℝ)^2) :=
    le_trans (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) (by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le j1 (one_le_mul_of_one_le_of_one_le (by linarith) a)))
  calc
    _ ≤ 504*(J*(C*I*(N:ℝ)^2))*J := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [L0.trans p]
    _ < _ := by nlinarith [mul_lt_mul_of_pos_right i (by positivity : (0:ℝ) < I*N^2)]

end Torus
end FeedbackProof
end
