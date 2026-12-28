module

public import FeedbackRates.Proofs.HilbertRemainder

/-!
# Recovering the logarithmic radial displacement by an adjoint

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


variable {M : Matrix (Fin n) (Fin n) ℂ}

open scoped ComplexOrder in
theorem star_small (h : small M k B) : small Mᴴ k B := by
  obtain ⟨X,e,h⟩ := h
  refine ⟨Xᴴ,by rwa [rank_conjTranspose],fun i j => ?_⟩
  rw [conjTranspose_apply,conjTranspose_apply,← star_sub,norm_star]
  exact h j i

theorem adjoint_scalar (n : ℕ) (z : ℂ) : (scalarMatrix n z)ᴴ = scalarMatrix n (conj z) := by
  simp [scalarMatrix,Matrix.diagonal_conjTranspose]

theorem combine (p : 0 < n) (s : 0 ≤ σ) (a : ‖z‖ = 1)
    (c : exp σ * (2*‖u‖) ≤ n) (e : exp σ * (2*‖v‖) ≤ n)
    (d : (B+2)*n ≤ σ*k) :
    small (kernel n (z * Complex.exp (u/n)) + (kernel n (z * Complex.exp (v/n)))ᴴ -
      scalarMatrix n (u + conj v)) (k+k) (2 * exp (-(B*n))) := by
  have i := (accuracy p s u c d a).add (star_small (accuracy p s v e d a))
  rw [conjTranspose_sub,conjTranspose_sub,adjoint_scalar,unit_adjoint _ a,sub_neg_eq_add,
    sub_add_sub_comm,sub_add_add_cancel,← two_mul (exp (-(B*n))),scalarMatrix,scalarMatrix,Matrix.diagonal_add] at i
  exact i

/-- Algebraic addition of an adjoint at the chosen pair of places. -/
def coupling (n : ℕ) (a : A) (g f : G) :=
  (kernel n a).map g + ((kernel n a).map (starAlg*f)).transpose

theorem coupling_one (n : ℕ) (a : A) (g f : G) :
    conjugate (coupling n a g f) 1 =
      kernel n (included g a) + (kernel n (included f a))ᴴ := by
  rw [← algebraic,← algebraic]
  ext i j
  simp only [coupling,conjugate,Matrix.map_apply,Matrix.add_apply,transpose_apply,
    conjTranspose_apply,map_add,inc_apply,AlgEquiv.one_apply,AlgEquiv.mul_apply,
    star_coe,Complex.star_def]

end Hilbert
end Kummer
end FeedbackProof
end
