module

public import FeedbackRates.Proofs.Metric
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Integral traces and finite orders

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

theorem integral_rat {r : ℝ} (rat : ∃ q : ℚ, r = q) (a : IsIntegral ℤ r) :
    ∃ n : ℤ, r = n := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨q,rfl⟩ := rat
  have b : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℝ)).mp (by simpa using a)
  obtain ⟨n,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp b
  have : (n : ℚ) = q := by simpa using e
  exact ⟨n,by rw [← this,Rat.cast_intCast]⟩

theorem mat_injective : Function.Injective mat := by
  intro z w e
  exact Complex.ext (Matrix.ext_iff.mpr e 0 0) (Matrix.ext_iff.mpr e 1 0)

theorem trace_circle (z : Circle) :
    ((mat z).trace : ℂ) = (z : ℂ) + ↑z⁻¹ := by
  rw [Circle.coe_inv_eq_conj,Complex.add_conj,Matrix.trace_fin_two]
  simp [mat,two_mul]

theorem finite_trace (o : P.transpose * P = 1) (d : P.det = 1)
    {n : ℕ} (p : 0 < n) (e : P^n = 1) : IsIntegral ℤ P.trace := by
  obtain ⟨z,rfl⟩ := of_orthogonal o d
  have v : (z : ℂ)^n = 1 := mat_injective (by rw [mat_pow,e,mat_one])
  apply (isIntegral_algebraMap_iff (B := ℂ)).mp
  change IsIntegral ℤ ((mat z).trace : ℂ)
  rw [trace_circle,Circle.coe_inv]
  exact (IsIntegral.of_pow p (v.symm ▸ isIntegral_one : IsIntegral ℤ ((z:ℂ)^n))).add
    (IsIntegral.of_pow p (by rw [inv_pow,v,inv_one]; exact isIntegral_one))

theorem int_order (z : ℂ) {n : ℤ} (l : 0 ≤ n) (r : n ≤ 4)
    (e : (z^2 + 1)^2 = n * z^2) : ∃ j : ℕ, 0 < j ∧ z^j = 1 := by
  interval_cases n <;> norm_num at e
  · exact ⟨4,by decide,by linear_combination (z^2 - 1) * e⟩
  · exact ⟨6,by decide,by linear_combination (z^2 - 1) * e⟩
  · exact ⟨8,by decide,by linear_combination (z^4 - 1) * e⟩
  · exact ⟨12,by decide,by linear_combination ((z^6 - 1)*(z^2+1)) * e⟩
  · have : (z^2-1)^2 = 0 := by linear_combination e
    exact ⟨2,by decide,sub_eq_zero.mp (sq_eq_zero_iff.mp this)⟩

theorem trace_cond (o : P.transpose * P = 1) (d : P.det = 1)
    (h : ∀ n : ℕ, 0 < n → P^n ≠ 1) :
    P.trace^2 < 4 ∧ ¬ ∃ n : ℤ, P.trace^2 = n := by
  obtain ⟨z,rfl⟩ := of_orthogonal o d
  have l : (mat z).trace^2 ≤ 4 := by
    have a := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply,Circle.norm_coe] at a
    simp [Matrix.trace_fin_two,mat]
    nlinarith [sq_nonneg (z:ℂ).im]
  have ni : ¬ ∃ n : ℤ, (mat z).trace^2 = n := by
    rintro ⟨n,k⟩
    have l' : (n : ℝ) ≤ 4 := k ▸ l
    have p' : 0 ≤ (n : ℝ) := k ▸ sq_nonneg _
    have f : ((z:ℂ)^2+1)^2 = n * (z:ℂ)^2 := by
      have m : (z:ℂ)^2+1 = ((mat z).trace : ℂ) * (z:ℂ) := by
        rw [trace_circle,Circle.coe_inv,add_mul,inv_mul_cancel₀ (Circle.coe_ne_zero z),sq]
      rw [m,mul_pow,← Complex.ofReal_pow,k,Complex.ofReal_intCast]
    obtain ⟨j,pj,y⟩ := int_order _ (by exact_mod_cast p') (by exact_mod_cast l') f
    exact h j pj (by rw [← mat_pow,y,mat_one])
  exact ⟨l.lt_of_ne fun k => ni ⟨4,by simpa using k⟩,ni⟩

theorem infinite_criterion (pg : G.PosDef) (d : P.det = 1)
    (mg : P.transpose * G * P = G) (q : ∃ q : ℚ, P.trace^2 = q) :
    (∀ n : ℕ, 0 < n → P^n ≠ 1) ↔ P.trace^2 < 4 ∧ ¬ ∃ n : ℤ, P.trace^2 = n := by
  obtain ⟨T,ht,e⟩ := frame pg
  have o := change_ort ht e mg
  have a := (change_det ht _).trans d
  constructor
  · intro i
    rw [← change_trace ht P]
    exact trace_cond o a (change_infinite ht i)
  · rintro ⟨_,h⟩ n hn f
    apply h
    apply integral_rat q
    rw [← change_trace ht P]
    exact (finite_trace o a hn (by rw [change_pow ht,f,changeBasis,Matrix.mul_one,T.mul_nonsing_inv ht])).pow 2

end Rot
end FeedbackProof
end
