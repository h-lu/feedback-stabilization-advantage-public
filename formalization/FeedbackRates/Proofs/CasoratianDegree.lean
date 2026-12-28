module

public import FeedbackRates.Proofs.CasoratianLeading

/-!
# Exact degree and nonvanishing by a Vandermonde determinant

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


variable [DecidableEq ι]

theorem nonsingular (e : Function.Injective p) (b : ∀ i, P i ≠ 0) :
    (highest p P).det ≠ 0 := by
  let A : Matrix ι ι ℂ := Matrix.of fun i j => p i ^ shift j
  have v : A.det ≠ 0 := by
    let u := (Fintype.equivFin ι).symm
    have a : A.submatrix u u = vandermonde (p ∘ u) := by
      ext i j
      simp [A,vandermonde_apply,u,shift]
    rw [← det_submatrix_equiv_self u A,a]
    exact det_vandermonde_ne_zero_iff.mpr (e.comp u.injective)
  change (Matrix.of fun i j => (P j).leadingCoeff * Aᵀ i j).det ≠ 0
  rw [det_mul_row,det_transpose]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => leadingCoeff_ne_zero.mpr (b i)) v

theorem exact_degree (e : Function.Injective p) (a : ∀ i, p i ≠ 0) (b : ∀ i, P i ≠ 0) :
    (array p P).det ≠ 0 ∧ (array p P).det.natDegree = degreeSum P := by
  have u : (array p P).det.coeff (degreeSum P) ≠ 0 := by
    rw [top a b]
    exact nonsingular e b
  exact ⟨fun w => u (by rw [w,coeff_zero]),
    le_antisymm (degree_le a b) (le_natDegree_of_ne_zero u)⟩

end LogMatrix.Casoratian
end FeedbackProof
end
