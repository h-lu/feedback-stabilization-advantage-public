module

public import Mathlib.LinearAlgebra.Vandermonde
public import FeedbackRates.Proofs.HermitePairs

/-!
# The leading coefficient of a discrete Wronskian with polynomial factors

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


def shift (i : ι) : ℕ := (Fintype.equivFin ι i).val

def array (p : ι → ℂ) (P : ι → ℂ[X]) : Matrix ι ι ℂ[X] :=
  Matrix.of fun j i => C (p i ^ shift j) * taylor (shift j:ℂ) (P i)

def highest (p : ι → ℂ) (P : ι → ℂ[X]) : Matrix ι ι ℂ :=
  Matrix.of fun j i => (P i).leadingCoeff * p i ^ shift j

def degreeSum (P : ι → ℂ[X]) := ∑ i, (P i).natDegree

theorem entry (a : ∀ i, p i ≠ 0) (b : ∀ i, P i ≠ 0) (j i : ι) :
    array p P j i ≠ 0 ∧ (array p P j i).natDegree = (P i).natDegree ∧
    (array p P j i).leadingCoeff = highest p P j i := by
  rw [array,of_apply]
  have e := pow_ne_zero (shift j) (a i)
  refine ⟨mul_ne_zero (C_ne_zero.mpr e) (mt (taylor_eq_zero _ _).mp (b i)),?_,?_⟩
  · rw [natDegree_C_mul e,natDegree_taylor]
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_taylor,mul_comm]
  rfl

theorem product_degree (a : ∀ i, p i ≠ 0) (b : ∀ i, P i ≠ 0) (u : Equiv.Perm ι) :
    (∏ i, array p P (u i) i).natDegree = degreeSum P := by
  rw [natDegree_prod _ _ fun i _ => (entry a b _ _).1]
  exact Finset.sum_congr rfl fun i _ => (entry a b _ _).2.1

variable [DecidableEq ι]

theorem top (a : ∀ i, p i ≠ 0) (b : ∀ i, P i ≠ 0) :
    (array p P).det.coeff (degreeSum P) = (highest p P).det := by
  rw [det_apply',det_apply',finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro u _
  rw [coeff_intCast_mul,← product_degree a b u,coeff_natDegree,leadingCoeff_prod]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => (entry a b _ _).2.2)

theorem degree_le (a : ∀ i, p i ≠ 0) (b : ∀ i, P i ≠ 0) :
    (array p P).det.natDegree ≤ degreeSum P := by
  rw [det_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun u _ =>
    (natDegree_smul_le _ _).trans_eq (product_degree a b u)

end LogMatrix.Casoratian
end FeedbackProof
end
