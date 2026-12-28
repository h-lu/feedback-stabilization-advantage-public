module

public import FeedbackRates.Proofs.RotorTaylor

/-!
# Changing one coordinate of a product of four factors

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

def columnFactor (F : Four (Layout N n b d)) (x : Four ℝ) (f : Four ℤ[X])
    (S : Finset (Fin 4)) (i j : Sites N) (s : Fin 4) :=
  (F s).term (x s) (f s) (s ∈ S) (i s) (j s)

def piece (F : Four (Layout N n b d)) (x : Four ℝ) (f : Four ℤ[X])
    (S : Finset (Fin 4)) (i j : Sites N) := ∏ s, columnFactor F x f S i j s

def otherFactors (F : Four (Layout N n b d)) (x : Four ℝ) (f : Four ℤ[X])
    (S : Finset (Fin 4)) (s : Fin 4) (i j : Sites N) :=
  ∏ r ∈ Finset.univ.erase s, columnFactor F x f S i j r

theorem other_eq (F : Four (Layout N n b d)) (x : Four ℝ) (f : Four ℤ[X])
    (S : Finset (Fin 4)) (i : Sites N) {j a : Sites N} (e : forget s j = forget s a) :
    otherFactors F x f S s i j = otherFactors F x f S s i a := by
  refine Finset.prod_congr rfl fun r v => ?_
  have h : j r = a r := congrFun e ⟨r,(Finset.mem_erase.mp v).1⟩
  rw [columnFactor,columnFactor,h]

theorem piece_sub (F : Four (Layout N n b d)) (x : Four ℝ) (f : Four ℤ[X])
    (h : s ∉ S) (i j : Sites N) :
    piece F x f S i j - piece F x f (insert s S) i j =
    otherFactors F x f S s i j *
      ((F s).term (x s) (f s) False (i s) (j s) -
       (F s).term (x s) (f s) True (i s) (j s)) := by
  have u : otherFactors F x f (insert s S) s i j = otherFactors F x f S s i j := by
    refine Finset.prod_congr rfl fun r v => ?_
    simp [columnFactor,Layout.term, (Finset.mem_erase.mp v).1]
  have a (T : Finset (Fin 4)) : piece F x f T i j =
      otherFactors F x f T s i j * columnFactor F x f T i j s :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ s)).symm
  rw [a,a,u,← mul_sub]
  simp [columnFactor,Layout.term,h]

theorem other_le (F : Four (Layout N n b d)) (pn : 0 < n) (p : 0 < N) (v : N = n*b)
    {f : Four ℤ[X]} (g : ∀ s, good n b (x s) E δ)
    (h : ∀ s, Ready b (x s) E L (f s)) (S : Finset (Fin 4)) (s : Fin 4) (i j : Sites N) :
    ‖otherFactors F x f S s i j‖ ≤ E^6 := by
  rw [otherFactors,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun t _ => (F t).term_le pn p v (g t) (h t) (t ∈ S) (i t) (j t))).trans_eq ?_
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin,← pow_mul]

theorem piece_approx (F : Four (Layout N n b d)) (pn : 0 < n) (p : 0 < N) (v : N = n*b)
    {f : Four ℤ[X]} (g : ∀ s, good n b (x s) E δ) (u : ∀ s, x s ≠ 0)
    (h : ∀ s, Ready b (x s) E L (f s)) (e : 0 ≤ E)
    (tail : ∀ z : ℂ, ‖z‖ ≤ radius δ → ‖regular z - partialSum k z‖ ≤ E*ε)
    (w : s ∉ S) (i a : Sites N) :
    ∃ Q : ℂ[X], Q.natDegree ≤ k+L ∧ ∀ j : Sites N, forget s j = forget s a →
      (F s).color (j s) = (F s).color (a s) → j s ∉ (F s).bad δ →
      ‖piece F x f S i j - piece F x f (insert s S) i j - Q.eval ((j s).val:ℂ)‖ ≤ E^10*ε := by
  obtain ⟨Q,r,m⟩ := (F s).approx pn p v (u s) (g s) (h s) e tail (i s) (a s)
  refine ⟨C (otherFactors F x f S s i a) * Q,(natDegree_C_mul_le ..).trans r,fun j l z j' => ?_⟩
  rw [piece_sub F x f w,other_eq F x f S i l,eval_mul,eval_C,← mul_sub,norm_mul]
  exact (mul_le_mul (other_le F pn p v g h S s i a) (m (j s) z j') (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

end Kummer.Clock.Rotor
end FeedbackProof
end
