module

public import FeedbackRates.Proofs.Approach

/-!
# Spectral bounds from diagonal entries of triangular products

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d} {P Q : Mat d} {r : ℝ}

theorem diagonal_mul (p : P.IsUpperTriangular) (q : Q.IsUpperTriangular) (i : Fin d) :
    (P*Q) i i = P i i * Q i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ ne
    rcases ne.lt_or_gt with lt|gt
    · rw [p lt,zero_mul]
    rw [q gt,mul_zero]
  simp

theorem triangular_prod (h : upper A) (w : Word m) : (prod A w).IsUpperTriangular := by
  induction w with
  | nil => exact Matrix.blockTriangular_one
  | cons i w ih =>
    rw [prod_cons]
    exact ih.mul (h i)

theorem diagonal_prod (h : upper A) (w : Word m) (i : Fin d) :
    prod A w i i = (w.map fun j => A j i i).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [prod_cons,diagonal_mul (triangular_prod h w) (h j),ih]
    simp [mul_comm]

theorem triangular_rho (p : P.IsUpperTriangular) (pr : 0 ≤ r) (b : ∀ i, |P i i| ≤ r) :
    rho P ≤ r := by
  let Q := P.map Complex.ofReal
  have u : Q.IsUpperTriangular := by
    intro i j h
    simp [Q,p h]
  apply ENNReal.toReal_le_of_le_ofReal pr
  rw [spectralRadius,quasispectrum_eq_spectrum_union_zero]
  refine iSup_le fun z => iSup_le fun h => ?_
  rcases h with h|h
  · change z ∈ spectrum ℂ Q at h
    have t : (algebraMap ℂ _ z - Q).IsUpperTriangular :=
      (Matrix.blockTriangular_algebraMap z).sub u
    rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,Matrix.det_of_isUpperTriangular t,
      isUnit_iff_ne_zero,not_not,Finset.prod_eq_zero_iff] at h
    obtain ⟨i,_,h⟩ := h
    rw [Matrix.sub_apply,Matrix.algebraMap_eq_diagonal,Matrix.diagonal_apply_eq,sub_eq_zero] at h
    change z = (P i i:ℂ) at h
    rw [h,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa using b i)
  change z = 0 at h
  simp [h]

theorem triangular_L [NeZero m] [NeZero d] (h : upper A) (w : Word m)
    (pr : 0 ≤ r) (b : ∀ i, |prod A w i i| ≤ r) :
    L A^w.length ≤ r :=
  (L_pow_rho A w).trans (triangular_rho (triangular_prod h w) pr b)

theorem diagonal_lower [NeZero m] [NeZero d] (p : 0 < r)
    (b : ∀ w : Word m, ∃ i, r^w.length ≤ |prod A w i i|) : r ≤ L A := by
  by_contra! lt
  obtain ⟨w,_,u⟩ := (L_iff eucl_norm p).mp lt
  obtain ⟨i,l⟩ := b w
  exact u.not_ge (l.trans (op_entry _ i i))

end FeedbackProof
end
