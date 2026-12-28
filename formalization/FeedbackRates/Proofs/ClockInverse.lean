module

public import FeedbackRates.Proofs.ClockLabels

/-!
# Cyclic multiplication and bounded inverses, including non-real embeddings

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

def basisRow (n : ℕ) (z : A) :=
  Matrix.of fun i j : Fin n => (z^i.val)^j.val

def dualCol (n : ℕ) (z : A) :=
  Matrix.of fun i j : Fin n => ((z^j.val)^i.val)⁻¹ / (n:A)

theorem dual (a : IsPrimitiveRoot z n) (p : 0 < n) :
    basisRow n z * dualCol n z = 1 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,basisRow,dualCol,of_apply,← mul_div_assoc,← Finset.sum_div,
    law a,Matrix.one_apply]
  split
  · exact div_self (by exact_mod_cast p.ne')
  exact zero_div _

theorem decompose (n : ℕ) (z w : A) :
    cyclic n z w = dualCol n z * diagonal (fun i => w^i.val) * basisRow n z := by
  apply Matrix.ext
  intro i j
  rw [cyclic,of_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,dualCol,basisRow,of_apply,of_apply,mul_pow,mul_pow,inv_pow,
    pow_right_comm z k.val j.val,pow_right_comm z k.val i.val]
  ring

theorem compose (a : IsPrimitiveRoot z n) (p : 0 < n) (r s : A) :
    cyclic n z r * cyclic n z s = cyclic n z (r*s) := by
  rw [decompose,decompose,decompose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basisRow n z),dual a p,Matrix.one_mul,← Matrix.mul_assoc
    (diagonal (fun i : Fin n => r^i.val)),Matrix.diagonal_mul_diagonal]
  simp only [mul_pow]

theorem invert (a : IsPrimitiveRoot z n) (p : 0 < n) (h : w ≠ 0) :
    cyclic n z w⁻¹ * cyclic n z w = 1 := by
  rw [compose a p,inv_mul_cancel₀ h,decompose]
  simp only [one_pow,Matrix.diagonal_one,Matrix.mul_one]
  exact mul_eq_one_comm.mp (dual a p)

theorem invert_at (a : (z:ℂ) = primitive n) (p : 0 < n) (h : w ≠ 0) (g : G) :
    conjugate (cyclic n z w⁻¹) g * conjugate (cyclic n z w) g = 1 := by
  have v : IsPrimitiveRoot ((algebraicClosure ℚ ℂ).val z) n := by
    change IsPrimitiveRoot (z:ℂ) n
    rw [a]
    exact is_primitive p
  have u := v.of_map_of_injective (algebraicClosure ℚ ℂ).val.injective
  rw [conjugate,conjugate,← Matrix.map_mul,invert u p h,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem inv_marked (l : marked n t r) : marked n (-t) (r⁻¹) := by
  intro i
  refine ⟨by simpa only [one_div,Pi.inv_apply] using (pure.one n).div (l i).1,?_⟩
  rw [Pi.inv_apply,Pi.neg_apply,IntermediateField.coe_inv,(l i).2,neg_div,
    Real.exp_neg,Complex.ofReal_inv]

theorem inverse_bound (p : 0 < n) (a : (z:ℂ) = primitive n) (u : marked n t r)
    (g : G) (i : ι) :
    bounded (conjugate (cyclic n z (r i)⁻¹) g) |t i| := by
  obtain ⟨_,_,h⟩ := labels p a (inv_marked u) g
  simpa only [Pi.neg_apply,Pi.inv_apply,abs_neg] using h.bound p (inv_marked u) i

end Clock

end Kummer
end FeedbackProof
end
