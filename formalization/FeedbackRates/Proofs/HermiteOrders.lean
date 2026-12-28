module

public import FeedbackRates.Proofs.HermitePrice

/-!
# Homogeneous denominators for the mixed derivatives

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}

theorem factor_price (f : Frame r x) (D n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {z : ℂ} {u v H : ℝ}, 1 ≤ H → price f D H z →
    price f D H (z*u) → price f D H (z*v) →
    ∀ i j : ℕ, i+j ≤ n → price f (n*D) (B*H) (z^n*(jetFactor u v i j : ℂ)) := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro z u v H h _ _ _ i j w
    simp only [show i = 0 by omega,show j = 0 by omega,jetFactor,pow_zero,zero_mul,
      mul_one,one_mul]
    exact (price.one f).grow le_rfl (by linarith)
  | succ n ih =>
    obtain ⟨B,b,s⟩ := ih
    let L := (r:ℝ)+(((n+1)*D:ℕ))+1+B
    refine ⟨L+(n+1:ℝ)+1,?_,?_⟩
    · unfold L
      linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) r,
        Nat.cast_nonneg (α:=ℝ) ((n+1)*D)]
    intro z u v H h t a q i j p
    have small : L*H ≤ (L+(n+1:ℝ)+1)*H := by
      have g : 0 ≤ H := by linarith
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n]) g
    have w := s h t a q
    cases j with
    | zero =>
      cases i with
      | zero =>
        have e := t.product_le (w 0 0 (by omega)) h
        rw [show z^(n+1)*(jetFactor u v 0 0:ℂ) =
          z*(z^n*(jetFactor u v 0 0:ℂ)) by ring]
        exact e.grow le_rfl small
      | succ i =>
        rw [show z^(n+1)*(jetFactor u v (i+1) 0:ℂ) =
          (z*v)*(z^n*(jetFactor u v i 0:ℂ)) by simp [jetFactor]; ring]
        exact (q.product_le (w i 0 (by omega)) h).grow le_rfl small
    | succ j =>
      have a' := a.product_le (w i j (by omega)) h
      have q' := t.product_le (w (i-1) j (by omega)) h
      have ip : (i:ℝ) ≤ (n+1:ℝ) := by exact_mod_cast (show i ≤ n+1 by omega)
      have e := a'.plus (q'.natural ip)
      rw [show z^(n+1)*(jetFactor u v i (j+1):ℂ) =
        z*u*(z^n*(jetFactor u v i j:ℂ)) + i*(z*(z^n*(jetFactor u v (i-1) j:ℂ))) by
          rw [jetFactor]; ring]
      refine e.grow le_rfl ?_
      change max (L*H) ((n+1:ℝ)+L*H)+1 ≤ _
      rw [max_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
      linarith only [h,le_mul_of_one_le_right
        (show 0 ≤ (n:ℝ)+1 by positivity) h]
end Hermite
end LogMatrix
end FeedbackProof
end
