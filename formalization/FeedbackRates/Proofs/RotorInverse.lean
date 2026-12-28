module

public import FeedbackRates.Proofs.RotorHeight

/-!
# The fourfold cyclic inverse and detection of algebraic rank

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

def tensor (M : Four (Matrix (Fin N) (Fin N) ℂ)) : Array4 N ℂ :=
  Matrix.of fun i j => ∏ s, M s (i s) (j s)

theorem tensor_mul (M U : Four (Matrix (Fin N) (Fin N) ℂ)) :
    tensor M * tensor U = tensor (fun s => M s * U s) := by
  ext i j
  rw [Matrix.mul_apply,tensor,tensor,tensor]
  simp only [Matrix.of_apply,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ => Fin N) (fun s j' => M s (i s) j' * U s j' (j s))).symm

theorem tensor_one (N : ℕ) :
    tensor (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
  ext i j
  simp [tensor,Matrix.one_apply,Finset.prod_ite_zero,funext_iff]

theorem tensor_bound {M : Four (Matrix (Fin N) (Fin N) ℂ)} (h : ∀ s, limitOn (M s) E)
    (i j : Sites N) : ‖tensor M i j‖ ≤ E^4 := by
  rw [tensor,of_apply,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun s _ => h s (i s) (j s))).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def enumerate (N : ℕ) : Fin (N^4) ≃ Sites N :=
  (Fintype.equivFinOfCardEq (α:=Sites N) (by rw [Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin])).symm

def flatten {α : Type} (Z : Array4 N α) := Z.submatrix (enumerate N) (enumerate N)

theorem flatten_controlled {Z : Array4 N A} (h : controlled Z B) : controlled (flatten Z) B := by
  obtain ⟨⟨m,d,l,v⟩,s⟩ := h
  exact ⟨⟨m,d,l,fun _ _ => v _ _⟩,fun g _ _ => s g _ _⟩

theorem resolve {Z : Array4 N A} {M U : Array4 N ℂ} {a : ℂ}
    (h : small (conjugate Z 1 - a • M) k ε) (e : 0 ≤ ε)
    (v : U * M = 1) (t : ∀ i j, ‖U i j‖ ≤ E^4)
    (w : (N:ℝ)^4*((N:ℝ)^4*(E^4*ε)) < ‖a‖) :
    N^4 ≤ (flatten Z).rank + k := by
  have z := (h.map (enumerate N) (enumerate N)).mul_left
    (N:=flatten U) (Y:=E^4) (fun _ _ => t _ _) (by positivity)
  unfold flatten at z
  rw [Matrix.submatrix_mul_equiv,mul_sub,Matrix.mul_smul,v,
    Matrix.submatrix_sub,Matrix.submatrix_smul,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    Matrix.submatrix_one_equiv,Matrix.smul_one_eq_diagonal] at z
  apply le_trans (rank_lower (by positivity) z (fun _ => by push_cast; exact w))
  apply Nat.add_le_add_right
  rw [← Matrix.submatrix_mul_equiv _ _ _ (enumerate N)]
  refine (Matrix.rank_mul_le_right ..).trans ?_
  rw [← conjugate_rank (flatten Z) 1]
  exact le_rfl

end Kummer.Clock.Rotor
end FeedbackProof
end
