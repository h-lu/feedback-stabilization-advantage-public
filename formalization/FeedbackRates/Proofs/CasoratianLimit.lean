module

public import FeedbackRates.Proofs.CasoratianFinite

/-!
# Removing all fixed row heights from the rank inequality

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}
variable {t : ι → ℝ} {E : ℕ}
variable {A D : ℕ} {S R : ℝ}
variable [Fintype κ] {T : ℕ} {δ : ℝ}

def slope (K J : ℕ) (B S : ℝ) := 2*B+(8+S)*K+J*exp (-S)
def gain (T : ℕ) (B σ : ℝ) := σ*T-(exp σ-1)*B

theorem leading {u v w x : ℝ} (p : 0 < J)
    (h : ∀ n : ℕ, 0 < n → u*(J*n^2:ℝ) ≤ v*(J*n^2:ℝ)+w*n+x) : u ≤ v := by
  by_contra! y
  have a : 0 < (u-v)*J := mul_pos (sub_pos.mpr y) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt ((|w|+|x|)/((u-v)*J))
  have t : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
  have c : 1 ≤ (n:ℝ) := by exact_mod_cast t
  have z := mul_lt_mul_of_pos_right ((div_lt_iff₀ a).mp hn) (by positivity : 0 < (n:ℝ))
  linarith only [z,h n t,mul_le_mul_of_nonneg_right (le_abs_self w) (Nat.cast_nonneg (α:=ℝ) n),
    le_abs_self x,le_mul_of_one_le_right (abs_nonneg x) c]

theorem log_size (p : 0 < n) (N J K : ℕ) :
    log (2*((N:ℝ)*(J*n^2*K)+1)) ≤ 2*n+2*((N:ℝ)*J*K+1) := by
  have c : 1 ≤ (n:ℝ) := by exact_mod_cast p
  calc
    _ ≤ log (2*((N:ℝ)*J*K+1)*(n:ℝ)^2) := Real.log_le_log (by positivity)
      (by nlinarith [one_le_pow₀ c (n:=2)])
    _ = log (2*((N:ℝ)*J*K+1))+2*log n := by
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
    _ ≤ _ := by linarith [Real.log_le_self (show 0 ≤ (n:ℝ) by positivity),
        Real.log_le_self (show 0 ≤ 2*((N:ℝ)*J*K+1) by positivity)]

theorem upper (p : 0 < n) (N J K : ℕ) (B S Y : ℝ) :
    price (J*n^2) N (J*n^2*K) J B S Y ≤
    slope K J B S * (J*n^2:ℝ) + 2*n +
      (Y+2*N*B+J*(exp (-S)*N+J)+J+1+2*(N*J*K+1:ℝ)) := by
  unfold price budget slope
  push_cast
  linarith only [log_size p N J K]

theorem gain_eq (n N J T : ℕ) (B σ : ℝ) :
    precision (J*n^2) N (J*n^2*T) J B σ =
    gain T B σ * (J*n^2:ℝ) - (σ*J+(exp σ-1)*N*B+2*B+2*J) := by
  unfold precision gain
  push_cast
  ring


theorem asymptotic (j : 0 < J) (k : 0 < K) (e : 0 < T)
    (b : 0 ≤ B) (s : 0 ≤ S) (r : 0 ≤ σ)
    (x : Function.Injective t) (l : ∀ i, |t i| ≤ B)
    (z : 0 < D) (u : (D:ℝ) ≤ exp B) (p : ∀ i, (D:ℂ)*powers t i ∈ integral)
    (v : ∀ a i, V a i ∈ integral) (h : ∀ a, o a ≤ J) (a : ample V o K)
    (q : 0 ≤ δ) (d : δ + (T+(K:ℝ))*(moments t V o).rank ≤ (Fintype.card ι:ℝ)*K) :
    δ * gain T B σ ≤ (Fintype.card ι:ℝ)*K * slope K J B S := by
  let N := Fintype.card ι
  let Y := ∑ a, ∑ i, ‖V a i‖
  have y : 0 ≤ Y := by unfold Y; positivity
  have w (a i) : ‖V a i‖ ≤ exp Y := by
    have t : ‖V a i‖ ≤ Y :=
      (Finset.single_le_sum (f := fun i => ‖V a i‖) (by intros; positivity)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun a => ∑ i, ‖V a i‖)
          (by intros; positivity) (Finset.mem_univ a))
    linarith [Real.add_one_le_exp Y]
  apply leading (w:=(N:ℝ)*K*2) (x:=(N:ℝ)*K*
    (Y+2*N*B+J*(exp (-S)*N+J)+J+1+2*(N*J*K+1:ℝ))+
    δ*(σ*J+(exp σ-1)*N*B+2*B+2*J)) j
  intro n pn
  let M := J*n^2
  have pm : 0 < M := by unfold M; positivity
  have t1 : J ≤ M*T := by
    simpa only [M,mul_assoc] using (le_mul_of_one_le_right' (a:=J)
      (show 1 ≤ n^2*T by exact Nat.mul_pos (by positivity) e))
  have t2 : n^2*K*J = M*K := by unfold M; ring
  have t3 : δ*M + ((↑(M*T):ℝ)+M*K)*(moments t V o).rank ≤ (N:ℝ)*(M*K:ℝ) := by
    rw [Nat.cast_mul M T]
    dsimp only [N]
    linarith only [mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) M)]
  have f := finite j (Nat.mul_pos pm k) t1 t2 y b s r x l z u p v w h a
    (mul_nonneg q (Nat.cast_nonneg _)) t3
  have g : δ * precision M N (M*T) J B σ ≤ (N:ℝ)*K * price M N (M*K) J B S Y := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr pm)
    dsimp only [N]
    linarith only [f]
  dsimp only [M] at g
  have m := g.trans (mul_le_mul_of_nonneg_left (upper pn N J K B S Y) (by positivity))
  rw [gain_eq] at m
  dsimp only [N] at m ⊢
  linarith only [m]

end LogMatrix.Casoratian
end FeedbackProof
end
