module

public import FeedbackRates.Proofs.CasoratianCompression

/-!
# A direct determinant bound with one common integer denominator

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

variable [Fintype κ] {U W : Matrix κ ι ℂ} {D : ℕ} {S : ℝ}
open Kummer.Estimate (approximates expense)

theorem det_minimum [DecidableEq ι] {Z : Matrix ι ι ℂ}
    (h : ∀ i j, Z i j ∈ integral) (e : Z.det ≠ 0) : 1 ≤ ‖Z.det‖ := by
  have t : Z.det ∈ integral := by
    rw [det_apply']
    apply integral.sum_mem
    intro a _
    exact integral.mul_mem ⟨_,by rw [Int.coe_castRingHom]⟩
      (integral.prod_mem fun _ _ => h _ _)
  obtain ⟨z,hz⟩ := RingHom.mem_range.mp t
  change (z:ℂ) = Z.det at hz
  have u : z ≠ 0 := by rintro rfl; simp [← hz] at e
  rw [← hz,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs u

omit [Fintype κ] in
theorem read_low (s : 0 ≤ S) (z : Kummer.Estimate.bounded W B) (e : Kummer.Estimate.bounded (W-U) (B-S)) :
    approximates W (B+1) S U.rank := by
  refine ⟨U,W-U,(add_sub_cancel _ _).symm,le_rfl,?_,?_⟩
  · intro i j
    rw [show U i j = W i j - (W-U) i j by simp,Real.exp_add]
    refine (norm_sub_le _ _).trans ((add_le_add (z i j) (e i j)).trans ?_)
    have a : exp (B-S) ≤ exp B := Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.add_one_le_exp 1,Real.exp_pos B]
  intro i j
  exact (e i j).trans (Real.exp_le_exp.mpr (by linarith))

theorem integer_bound (p : 0 ≤ S) (b : 0 ≤ B)
    (h : ∀ i j, W i j ∈ integral) (u : approximates W B S n) :
    ((W.rank:ℝ)-n)*S ≤ expense W.rank B := by
  rcases le_total W.rank n with t|t
  · have a : 0 ≤ log (2*((W.rank:ℝ)+1)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) W.rank])
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast t)) p).trans
      (by unfold expense; positivity)
  obtain ⟨r,c,w⟩ := Spectrum.Cluster.square W
  have q := (Kummer.Estimate.minor_defect (d:=W.rank-n) r c u (by omega)).det_bound p
  have j := Real.one_le_exp_iff.mp ((det_minimum (fun i j => h (r i) (c j)) w).trans q)
  rw [Fintype.card_fin,Nat.cast_sub t] at j
  exact sub_nonneg.mp j

theorem rational_bound (p : 0 ≤ S) (b : 0 ≤ B+1+Y)
    (d : D ≠ 0) (y : (D:ℝ) ≤ exp Y) (h : ∀ i j, (D:ℂ)*W i j ∈ integral)
    (z : Kummer.Estimate.bounded W B) (e : Kummer.Estimate.bounded (W-U) (B-S)) :
    ((W.rank:ℝ)-U.rank)*S ≤ expense W.rank (B+1+Y) := by
  have a := Kummer.Estimate.scale (c := (D:ℂ)) (by simpa using y) (read_low p z e)
  have r := integer_bound (W:=(D:ℂ) • W) p b (fun i j => h i j) a
  rwa [Kummer.Estimate.scale_eq (Nat.cast_ne_zero.mpr d)] at r

end LogMatrix.Casoratian
end FeedbackProof
end
