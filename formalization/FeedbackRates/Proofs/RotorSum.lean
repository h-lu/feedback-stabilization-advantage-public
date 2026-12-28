module

public import FeedbackRates.Proofs.RotorStep

/-!
# A single rank bound for all the terms in an expanded polynomial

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

variable {F : Four (Layout N n b d)} {x : Four ℝ}
variable {s : Fin 4} {S : Finset (Fin 4)} {P : κ → Four ℤ[X]}

variable [Fintype κ]

def stage (F : Four (Layout N n b d)) (x : Four ℝ) (P : κ → Four ℤ[X])
    (S : Finset (Fin 4)) : Array4 N ℂ := Matrix.of fun i j => ∑ l, piece F x (P l) S i j

def cost (N d D : ℕ) (δ : ℝ) := N^3*((4*d+1)*(D+1)+2*⌈δ*N⌉₊)

theorem one_stage (F : Four (Layout N n b d)) (pn : 0 < n) (p : 0 < N) (v : N = n*b)
    (g : ∀ s, good n b (x s) E δ) (u : ∀ s, x s ≠ 0)
    (h : ∀ i s, Ready b (x s) E L (P i s)) (e : 0 ≤ E) (t : 0 ≤ ε)
    (c : (Fintype.card κ:ℝ) ≤ E)
    (tail : ∀ z : ℂ, ‖z‖ ≤ radius δ → ‖regular z - partialSum k z‖ ≤ E*ε)
    (w : s ∉ S) :
    small (stage F x P S - stage F x P (insert s S)) (cost N d (k+L) δ) (E^11*ε) := by
  apply small.mono (n:=N^3*(Fintype.card ↥(interval d)*(k+L+1)+((F s).bad δ).card))
    (Y:=E^11*ε) _ _ le_rfl
  · apply along s (F s).color ((F s).bad δ) (by positivity)
    intro i j r
    by_cases l : ∃ a : Sites N, forget s a = j ∧ (F s).color (a s) = r
    · obtain ⟨a,rfl,rfl⟩ := l
      choose Q deg val using fun z => piece_approx F pn p v g u (h z) e tail w i a
      refine ⟨∑ z, Q z,natDegree_sum_le_of_forall_le _ _ (fun z _ => deg z),
        fun j f y z => ?_⟩
      rw [Matrix.sub_apply,stage,stage,of_apply,of_apply,eval_finsetSum,← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (E^10*ε)
        (fun m _ => val m j f y z)).trans ?_)
      rw [Finset.card_univ,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ E^10*ε)).trans_eq (by ring)
    exact ⟨0,by simp,fun a e v => (l ⟨a,e,v⟩).elim⟩
  rw [cost,Fintype.card_coe,interval_card]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left ((F s).card_bad _) _)

theorem stages (F : Four (Layout N n b d)) (pn : 0 < n) (p : 0 < N) (v : N = n*b)
    (g : ∀ s, good n b (x s) E δ) (u : ∀ s, x s ≠ 0)
    (h : ∀ i s, Ready b (x s) E L (P i s)) (e : 0 ≤ E) (t : 0 ≤ ε)
    (c : (Fintype.card κ:ℝ) ≤ E)
    (tail : ∀ z : ℂ, ‖z‖ ≤ radius δ → ‖regular z - partialSum k z‖ ≤ E*ε)
    (S : Finset (Fin 4)) :
    small (stage F x P ∅ - stage F x P S) (S.card*cost N d (k+L) δ) (S.card*(E^11*ε)) := by
  induction S using Finset.induction_on with
  | empty => simp only [sub_self,Finset.card_empty,Nat.cast_zero,zero_mul]
             exact ⟨0,by simp,by simp⟩
  | @insert a A ha ih =>
    have w := plus ih (one_stage F pn p v g u h e t c tail ha)
    rw [sub_add_sub_cancel] at w
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_mul,one_mul]
    exact w

end Kummer.Clock.Rotor
end FeedbackProof
end
