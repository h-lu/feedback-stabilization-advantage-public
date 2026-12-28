module

public import FeedbackRates.Proofs.WeylRemainder

/-!
# The scalar of a Fourier commutator at exponential accuracy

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

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

theorem inv_power_map (g : G) (a : A) (n : ℕ) :
    conjugate (power n a⁻¹) g = power n (included g a)⁻¹ := by
  simp only [conjugate,power,Matrix.diagonal_map (map_zero _),map_pow,map_inv₀]

theorem commute_map (n : ℕ) (z w s : A) (g : G) :
    conjugate (commute n z w s) g = conjugate (cyclic n z w⁻¹) g *
      power n (included g s) * conjugate (cyclic n z w) g * power n (included g s)⁻¹ := by
  simp only [conjugate,commute,power,Matrix.map_mul,Matrix.diagonal_map (map_zero _),map_pow,
    map_inv₀]

theorem shift_range (p : 0 < n) (u : ℂ) :
    limitOn (phaseShift n u) (exp ‖u‖) := by
  intro i j
  rw [phaseShift,cyclic,of_apply]
  apply (norm_sum_le _ _).trans
  have q : 0 < (n:ℝ) := by exact_mod_cast p
  apply (Finset.sum_le_card_nsmul _ _ (exp ‖u‖ / n) ?_).trans
  · rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ q.ne']
  intro l _
  rw [norm_div,mul_pow,mul_pow,norm_mul,norm_mul,inv_pow,norm_inv,
    norm_pow (_ ^ i.val),norm_pow (_ ^ j.val),norm_pow (primitive n),norm_pow (primitive n),
    (is_primitive p).norm'_eq_one p.ne',one_pow,one_pow,one_pow,one_pow,inv_one,one_mul,mul_one,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mark_range p u l) q.le

theorem read (p : 0 < n) (a : included g z = primitive n)
    (b : included g w = mark n u) (d : included g s = mark n v)
    (e : small (discrepancy n u v) k B) :
    small (conjugate (commute n z w s) g - scalarMatrix n (center n u v))
      k (n*(exp ‖v‖*(n*(exp ‖u‖ * B)))) := by
  have l : limitOn (conjugate (cyclic n z w⁻¹) g) (exp ‖u‖) := by
    rw [cyclic_map,a,map_inv₀,b,show (mark n u)⁻¹ = mark n (-u) by
      rw [mark,mark,neg_div,Complex.exp_neg],← show phaseShift n (-u) = cyclic n
        (primitive n) (mark n (-u)) from rfl,← norm_neg u]
    exact shift_range p _
  have j : limitOn (power n (mark n v)⁻¹) (exp ‖v‖) := by
    rw [power,show (mark n v)⁻¹ = mark n (-v) by rw [mark,mark,neg_div,Complex.exp_neg],
      ← norm_neg v]
    exact limitOn.diag (mark_range p _)
  have r := ((e.mul_left l (Real.exp_pos _).le).mul_right j (Real.exp_pos _).le).neg
  have h : conjugate (cyclic n z w⁻¹) g * phaseShift n u = 1 := by
    have a' : IsPrimitiveRoot z n :=
      (show IsPrimitiveRoot (included g z) n by rw [a]; exact is_primitive p).of_map_of_injective
        (included g).injective
    have q : w ≠ 0 := fun f => Complex.exp_ne_zero _ (b.symm.trans (by rw [f,map_zero]))
    rw [show phaseShift n u = conjugate (cyclic n z w) g by rw [cyclic_map,a,b]; rfl,
      conjugate,conjugate,← Matrix.map_mul,invert a' p q,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have q : mark n v ≠ 0 := Complex.exp_ne_zero _
  rw [discrepancy,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,h,
    Matrix.one_mul,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,inverse_power q,
    neg_sub] at r
  rw [commute_map,d,cyclic_map n z w g,a,b,
    show scalarMatrix n (center n u v) = center n u v • (1 : Matrix (Fin n) (Fin n) ℂ) by
      rw [scalarMatrix,← Matrix.diagonal_one,← Matrix.diagonal_smul]
      congr 1
      ext
      simp]
  exact r

end Weyl

end Clock

end Kummer
end FeedbackProof
end
