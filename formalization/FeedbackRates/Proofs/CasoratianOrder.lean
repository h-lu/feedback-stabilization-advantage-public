module

public import FeedbackRates.Proofs.CasoratianDegree

/-!
# Column conditions give additive orders in the determinant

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


variable [DecidableEq ι] {o : ι → ℕ} {A : Matrix ι ι ℂ[X]} {V : Matrix ι ι ℂ}

theorem columns (h : ∀ j i, X ^ o i ∣ A j i) : X ^ (∑ i, o i) ∣ A.det := by
  rw [det_apply',← Finset.prod_pow_eq_pow_sum]
  refine Finset.dvd_sum fun u _ => dvd_mul_of_dvd_right ?_ _
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (u i) i

theorem change (x : ℂ) (a : A.det ≠ 0) (b : V.det ≠ 0)
    (e : ∀ j i, ∀ k < o i, ∑ z, V z i * (taylor x (A j z)).coeff k = 0) :
    ∑ i, o i ≤ rootMultiplicity x A.det := by
  let T := (taylorAlgHom x).toRingHom
  have h : ∀ j i, X ^ o i ∣ (T.mapMatrix A * C.mapMatrix V) j i := by
    intro j i
    apply X_pow_dvd_iff.mpr
    intro k l
    rw [Matrix.mul_apply,finsetSum_coeff]
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (e j i k l)
    change (taylor x (A j z) * C (V z i)).coeff k = _
    rw [mul_comm,coeff_C_mul]
  have w := columns h
  rw [det_mul,← T.map_det,← C.map_det] at w
  rw [le_rootMultiplicity_iff a,X_sub_C_pow_dvd_iff]
  change X ^ _ ∣ T A.det
  have bv : IsUnit (C V.det : ℂ[X]) := (isUnit_iff_ne_zero.mpr b).map C
  exact (bv.dvd_mul_right).mp w

end LogMatrix.Casoratian
end FeedbackProof
end
