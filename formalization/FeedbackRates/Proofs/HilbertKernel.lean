module

public import FeedbackRates.Proofs.HilbertEntire

/-!
# The discrete Cauchy matrix on consecutive integers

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

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


/-- The diagonal uses the field convention for division by zero. -/
def kernel {F : Type} [Field F] (n : ℕ) (z : F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => (n:F) / ((j.val:F) - i.val) * (z^i.val / z^j.val)

theorem algebraic (n : ℕ) (z : A) (g : G) :
    conjugate (kernel n z) g = kernel n (included g z) := by
  ext
  simp only [conjugate,kernel,map_apply,of_apply,map_mul,map_div₀,map_pow,map_sub,map_natCast]

theorem adjoint (n : ℕ) (z : ℂ) :
    (kernel n z)ᴴ = -kernel n (conj z)⁻¹ := by
  ext i j
  simp only [kernel,conjTranspose_apply,Matrix.neg_apply,of_apply,Complex.star_def,
    map_mul,map_div₀,map_pow,map_sub,Complex.conj_natCast,inv_pow,inv_div_inv]
  rw [← neg_sub,div_neg,neg_mul]

theorem unit_adjoint (n : ℕ) (a : ‖z‖ = 1) :
    (kernel n z)ᴴ = -kernel n z := by
  rw [adjoint,← Complex.inv_eq_conj a,inv_inv]

def level (u : ℂ) (i : Fin n) := (i.val:ℂ) * (u/n)

theorem level_ne (p : 0 < n) (v : u ≠ 0) {i j : Fin n} (e : i ≠ j) :
    level u i - level u j ≠ 0 := by
  rw [level,level,← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (fun l => e (Fin.ext (Nat.cast_injective l))))
    (div_ne_zero v (Nat.cast_ne_zero.mpr p.ne'))

theorem conjugation (p : 0 < n) (a : ‖z‖ = 1) (u : ℂ) (i j : Fin n) :
    (kernel n (z * Complex.exp (u/n)) - kernel n z - scalarMatrix n u) i j =
      -u * (z^i.val/z^j.val) * divExp (level u i - level u j) := by
  have z' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [a]; norm_num)
  by_cases b : u = 0
  · simp [b,scalarMatrix]
  by_cases l : i = j
  · subst j
    simp [kernel,scalarMatrix,origin,div_self (pow_ne_zero _ z')]
  rw [Matrix.sub_apply,Matrix.sub_apply,scalarMatrix,diagonal_apply_ne _ l,sub_zero,
    kernel,kernel,of_apply,of_apply,away (level_ne p b l),mul_pow,mul_pow,mul_div_mul_comm,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_sub]
  have h : (i.val:ℂ)-j.val ≠ 0 :=
    sub_ne_zero.mpr (fun e => l (Fin.ext (Nat.cast_injective e)))
  rw [level,level]
  generalize Complex.exp ((i.val:ℂ)*(u/n)-j.val*(u/n)) = d
  rw [← sub_mul,← neg_sub (i.val:ℂ) (j.val:ℂ)]
  field_simp
  ring

end Hilbert
end Kummer
end FeedbackProof
end
