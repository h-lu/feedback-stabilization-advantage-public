module

public import FeedbackRates.Proofs.LeastDirection
public import Mathlib.Analysis.Matrix.Order

/-!
# Change of metric for an infinite-order rotation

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

open scoped MatrixOrder in
theorem frame (hg : G.PosDef) : ∃ T : Mat 2, IsUnit T.det ∧ G = T.transpose * T := by
  have e : G = (CFC.sqrt G).transpose * CFC.sqrt G := by
    have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [h,CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hg.posSemidef)]
  refine ⟨CFC.sqrt G,isUnit_iff_ne_zero.mpr ?_,e⟩
  intro b
  have d := hg.det_pos
  rw [e,Matrix.det_mul,b,mul_zero] at d
  exact d.false

def changeBasis (T P : Mat 2) := T * P * T⁻¹

theorem intertwine (ht : IsUnit T.det) (P : Mat 2) :
    T * P = changeBasis T P * T := by
  rw [changeBasis,Matrix.mul_assoc (T*P),Matrix.nonsing_inv_mul _ ht,Matrix.mul_one]

theorem change_det (ht : IsUnit T.det) (P : Mat 2) : (changeBasis T P).det = P.det := by
  rw [changeBasis,Matrix.det_mul,Matrix.det_mul,Matrix.det_nonsing_inv,mul_comm T.det,
    mul_assoc,Ring.inverse_eq_inv,mul_inv_cancel₀ ht.ne_zero,mul_one]

theorem change_trace (ht : IsUnit T.det) (P : Mat 2) : (changeBasis T P).trace = P.trace := by
  rw [changeBasis,Matrix.trace_mul_comm,← Matrix.mul_assoc,T.nonsing_inv_mul ht,Matrix.one_mul]

theorem change_pow (ht : IsUnit T.det) (P : Mat 2) (n : ℕ) :
    changeBasis T P ^ n = changeBasis T (P ^ n) := by
  induction n with
  | zero => simp [changeBasis,T.mul_nonsing_inv ht]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ,changeBasis,changeBasis,changeBasis,
      Matrix.mul_assoc (T * P^n),← Matrix.mul_assoc T⁻¹,← Matrix.mul_assoc T⁻¹,
      T.nonsing_inv_mul ht,Matrix.one_mul,Matrix.mul_assoc T,Matrix.mul_assoc,Matrix.mul_assoc]

theorem change_infinite (ht : IsUnit T.det) (h : ∀ n : ℕ, 0 < n → P^n ≠ 1) :
    ∀ n : ℕ, 0 < n → changeBasis T P ^ n ≠ 1 := by
  intro n p eq
  rw [change_pow ht] at eq
  have e := intertwine ht (P^n)
  rw [eq,Matrix.one_mul] at e
  apply h n p
  rw [← Matrix.one_mul (P^n),← T.nonsing_inv_mul ht,Matrix.mul_assoc,e]

theorem change_ort (ht : IsUnit T.det) (e : G = T.transpose * T)
    (h : P.transpose * G * P = G) :
    (changeBasis T P).transpose * changeBasis T P = 1 := by
  calc
    _ = T⁻¹.transpose * (P.transpose * G * P) * T⁻¹ := by
      simp only [changeBasis, Matrix.transpose_mul,e,Matrix.mul_assoc]
    _ = (T*T⁻¹).transpose * (T*T⁻¹) := by
      rw [h,e,Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [T.mul_nonsing_inv ht,Matrix.transpose_one,Matrix.one_mul]

theorem metric_change (ht : IsUnit T.det) (e : G = T.transpose * T) (P : Mat 2) :
    op (metricNorm G) P = op eucl (changeBasis T P) := by
  have norm (x : Vec 2) : metricNorm G x = eucl (T.mulVec x) := by
    rw [metricNorm,e,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    simp only [dotProduct,sq,eucl]
  have sur : Function.Surjective T.mulVec := fun y => ⟨T⁻¹.mulVec y, by
    rw [Matrix.mulVec_mulVec,T.mul_nonsing_inv ht,Matrix.one_mulVec]⟩
  apply congrArg sSup
  ext r
  simp only [mem_ofPred_eq,norm,Matrix.mulVec_mulVec,intertwine ht P]
  simp only [← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨_,h,k⟩
  rintro ⟨x,h,k⟩
  obtain ⟨y,rfl⟩ := sur x
  exact ⟨y,h,k⟩


end Rot
open Rot

theorem prove_rotationThreshold :
  ∀ (B : Family 2 2) (G : Mat 2), unimod B → infiniteRotation G (B 0) →
    ∀ u : ℝ, 0 ≤ u →
      let A := duo (B 0) (Real.exp u • B 1)
      L A = 1 ∧ (F A < L A ↔ u < Real.log (op (metricNorm G) (B 1))) := by
  rintro B G g ⟨p,det,h,i⟩ u hu A
  obtain ⟨T,ht,e⟩ := frame p
  let D := fun j => changeBasis T (B j)
  let C := duo (D 0) (Real.exp u • D 1)
  have d : unimod D := fun j => by rw [show D j = _ from rfl,change_det ht,g]
  have m : ∀ j, T * A j = C j * T := by
    intro j
    fin_cases j
    · exact intertwine ht (B 0)
    change T * (Real.exp u • B 1) = (Real.exp u • changeBasis T (B 1)) * T
    rw [Matrix.mul_smul,Matrix.smul_mul,intertwine ht]
  obtain ⟨a,b⟩ := similar ht.ne_zero m
  rw [a,b,metric_change ht e]
  exact threshold d (change_ort ht e h) ((change_det ht _).trans det) (change_infinite ht i) hu

end FeedbackProof
end
