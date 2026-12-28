module

public import FeedbackRates.Proofs.RotorMatrix

/-!
# Common denominator and bounds at every conjugate of the fourfold matrix

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

variable [Fintype κ] {w : Four A} {x : Four ℝ} {P : κ → Four ℤ[X]}
variable {F : Four (Layout N n b d)}

theorem atom_clears {w : A} {q : ℚ} {f : ℤ[X]} (pn : 0 < n) (o : 0 < N)
    (a : z^N = 1) (u : w^N = (q:A)^n) (h : f.natDegree ≤ L) :
    clears (n^L * (N * q.den^n)) (atom N n z w f) := by
  rw [← Rat.cast_pow] at u
  have t := clears.cyclic_matrix o a u
  rw [Rat.den_pow] at t
  intro i j
  rw [atom,of_apply,Nat.cast_mul,Nat.cast_pow,mul_mul_mul_comm]
  exact (Sieve.integral pn h _ _).mul (t i j)

theorem denominator4 (pn : 0 < n) (pb : 0 < b) (o : 0 < N) (v : N = n*b)
    (a : (z:ℂ) = primitive N) (u : marked b x w)
    (h : ∀ i s, Ready b (x s) E L (P i s)) (w₁ : (N:ℝ) ≤ E) (w₂ : (n:ℝ)^L ≤ E)
    (r : ∀ s, ∃ q : ℚ, exp (x s) = (q:ℝ) ∧ (q.den:ℝ)^n ≤ E) (hB : E^12 ≤ exp B) :
    denominator (probe4 N n z w P) B := by
  choose q e c using r
  have y : z^N = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow,a,(is_primitive o).pow_eq_one,IntermediateField.coe_one]
  have d (s) : w s ^ N = (q s:A)^n := by
    rw [v,Nat.mul_comm,pow_mul,constant_power pb (e s) (u s).2]
  let D (s) := n^L*(N*(q s).den^n)
  have t : 0 ≤ E := (Nat.cast_nonneg N).trans w₁
  have f (s) : (D s:ℝ) ≤ E^3 := by
    unfold D
    push_cast
    exact (mul_le_mul w₂ (mul_le_mul w₁ (c s) (by positivity) t) (by positivity) t).trans_eq
      (by ring)
  refine ⟨∏ s, D s,Finset.prod_pos (fun s _ => by unfold D; have := (q s).den_pos; positivity),
    le_trans ?_ hB,fun i j => ?_⟩
  · rw [Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun s _ => f s)).trans_eq ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
  rw [probe4,of_apply,Finset.mul_sum,Nat.cast_prod]
  refine IsIntegral.sum _ fun l _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact IsIntegral.prod _ fun s _ => atom_clears pn o y (d s) (h l s).deg _ _

theorem height4 (pn : 0 < n) (o : 0 < N) (v : N = n*b)
    (a : (z:ℂ) = primitive N) (u : marked b x w)
    (h : ∀ i s, Ready b (x s) E L (P i s)) (s : ∀ j, good n b (x j) E δ)
    (y : 1 ≤ E) (w₁ : (Fintype.card κ:ℝ) ≤ E) (hB : E^12 ≤ exp B) (g : G) :
    bounded (conjugate (probe4 N n z w P) g) B := by
  have e := zero_le_one.trans y
  obtain ⟨_,_,f⟩ := labels o a (longer pn v u) g
  intro i j
  rw [conjugate,Matrix.map_apply,probe4,of_apply,map_sum]
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (E^8) ?_).trans ?_)
  · intro l _
    rw [map_prod,norm_prod]
    have H (r) : ‖included g (atom N n z (w r) (P l r) (i r) (j r))‖ ≤ E^2 := by
      rw [atom_at,norm_mul,sq]
      exact mul_le_mul ((h l r).on_disk _ (raw_le pn v _ _))
        ((f.bound o (longer pn v u) r _ _).trans (s r).1) (norm_nonneg _) e
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => H r)).trans_eq ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
  rw [Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ E*E^8 := by gcongr
    _ = E^9 := by ring
    _ ≤ E^12 := pow_le_pow_right₀ y (by norm_num)
    _ ≤ _ := hB

end Kummer.Clock.Rotor
end FeedbackProof
end
