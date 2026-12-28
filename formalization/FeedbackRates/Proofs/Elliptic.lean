module

public import FeedbackRates.Proofs.RotationTrace
public import FeedbackRates.Proofs.Normalize

/-!
# Elliptic metric and the rational trace test

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Rot
variable {P Q G T : Mat 2} {x y : Vec 2} {B : Family 2 2} {t u : ℝ}

theorem positive (herm : G 1 0 = G 0 1) (p : 0 < G 0 0) (d : 0 < G.det) :
    G.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [herm]
  intro x hx
  have e : G 0 0 * dotProduct (Star.star x) (G.mulVec x) =
      (G 0 0 * x 0 + G 0 1 * x 1)^2 + G.det * x 1 ^ 2 := by
    simp [Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,herm]
    ring
  apply pos_of_mul_pos_right _ p.le
  rw [e]
  by_cases b : x 1 = 0
  · have a : x 0 ≠ 0 := fun h => hx (by ext i; fin_cases i <;> simp [h,b])
    simpa only [b,mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      sq_pos_of_ne_zero (mul_ne_zero p.ne' a)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos d (sq_pos_of_ne_zero b))

theorem elliptic_pos (h : P.trace ^ 2 < 4 * P.det) : (ellipticMetric P).PosDef := by
  rw [Matrix.trace_fin_two,Matrix.det_fin_two] at h
  have z : P 1 0 ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    nlinarith [sq_nonneg (P 0 0 - P 1 1)]
  apply positive
  · simp [ellipticMetric]
  · rcases lt_or_gt_of_ne z with b|b
    · simp [ellipticMetric,b]
      linarith
    simp [ellipticMetric,b.not_gt,b]
  · rw [ellipticMetric,Matrix.det_smul,Fintype.card_fin,Matrix.det_fin_two]
    split <;> simp <;> linarith

theorem invariant (P : Mat 2) :
    P.transpose * ellipticMetric P * P = P.det • ellipticMetric P := by
  rw [ellipticMetric,Matrix.mul_smul,Matrix.smul_mul,smul_comm]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem recognize (q : rational B) (p : 0 < (B 0).det) :
    (traceTest (B 0) ↔ ∃ G, infiniteRotation G (normal B 0)) ∧
    (traceTest (B 0) → infiniteRotation (ellipticMetric (B 0)) (normal B 0)) := by
  have d := Plane.normal_det B 0 p
  have r := Plane.trace_rat B 0 q p
  have test : traceTest (B 0) ↔ (normal B 0).trace ^ 2 < 4 ∧
      ¬ ∃ n : ℤ, (normal B 0).trace ^ 2 = n := by
    rw [Plane.normal_trace _ _ p]
    exact and_iff_right p
  have direct (h : traceTest (B 0)) : infiniteRotation (ellipticMetric (B 0)) (normal B 0) := by
    have u := elliptic_pos ((div_lt_iff₀ p).mp h.2.1)
    have m : (normal B 0).transpose * ellipticMetric (B 0) * normal B 0 =
        ellipticMetric (B 0) := by
      rw [normal,scale,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
        invariant,smul_smul,← sq,Plane.cost_factor B 0 p.ne',abs_of_pos p,inv_smul_smul₀ p.ne']
    exact ⟨u,d,m,(infinite_criterion u d m r).mpr (test.mp h)⟩
  refine ⟨⟨fun h => ⟨_,direct h⟩,?_⟩,direct⟩
  rintro ⟨G,u,_,m,i⟩
  exact test.mpr ((infinite_criterion u d m r).mp i)

end Rot
end FeedbackProof
end
