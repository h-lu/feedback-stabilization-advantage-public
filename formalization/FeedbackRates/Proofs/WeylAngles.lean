module

public import FeedbackRates.Proofs.WeylApprox

/-!
# A complex displacement identity valid also for resonant exponentials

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

def mark (n : ℕ) (u : ℂ) := Complex.exp (u/n)

def affine (u : ℂ) (i j : Fin n) : ℂ :=
  (u+theta*((j.val:ℂ)-i.val))/n

def center (n : ℕ) (u v : ℂ) := Complex.exp (u*v/(theta*n))

def phaseShift (n : ℕ) (u : ℂ) := cyclic n (primitive n) (mark n u)

def discrepancy (n : ℕ) (u v : ℂ) :=
  center n u v • (phaseShift n u * power n (mark n v)) -
    power n (mark n v) * phaseShift n u

theorem exp_affine (u : ℂ) (i j : Fin n) :
    Complex.exp (affine u i j) =
      (primitive n ^ i.val)⁻¹ * mark n u * primitive n ^ j.val := by
  change _ = (Complex.exp (theta/n) ^ i.val)⁻¹ * _ * Complex.exp (theta/n) ^ j.val
  rw [mark,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_neg,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold affine
  ring

theorem exact_angle (_p : 0 < n) (u v : ℂ) (i j : Fin n) :
    center n u v * mark n v ^ j.val =
      mark n v ^ i.val * Complex.exp (v/theta * affine u i j) := by
  rw [mark,center,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add,
    ← Complex.exp_add,affine]
  congr 1
  have a := theta_ne
  field_simp
  ring

theorem cancel (a : ‖u‖ < ‖theta‖) (v : ℂ) :
    Complex.exp (v/theta*u)-1 = (Complex.exp u - 1)*quotient v u := by
  by_cases e : u = 0
  · simp [e]
  have d : Complex.exp u - 1 ≠ 0 := by
    intro h
    obtain ⟨j,t⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
    change u = (j:ℂ)*theta at t
    have k : j ≠ 0 := fun f => e (by simp [t,f])
    rw [t,norm_mul,Complex.norm_intCast] at a
    exact a.not_ge (le_mul_of_one_le_left (norm_nonneg _)
      (by exact_mod_cast Int.one_le_abs k))
  rw [quotient_apply e,mul_div_cancel₀ _ d]

theorem mark_pow (p : 0 < n) (u : ℂ) : mark n u ^ n = Complex.exp u := by
  rw [mark,← Complex.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast p.ne')]

theorem formula (p : 0 < n) (v : ℂ) {i j : Fin n} (a : ‖affine u i j‖ < ‖theta‖) :
    discrepancy n u v i j = mark n v ^ i.val *
      ((Complex.exp u - 1)/n) * quotient v (affine u i j) := by
  have h : phaseShift n u i j * (Complex.exp (affine u i j)-1) =
      (Complex.exp u - 1)/n := by
    rw [phaseShift,exp_affine,kernel_difference (is_primitive p).pow_eq_one,mark_pow p]
  rw [discrepancy,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,power,
    Matrix.mul_diagonal,Matrix.diagonal_mul,← h,← mul_assoc,
    mul_comm (center n u v),mul_assoc,exact_angle p]
  rw [show phaseShift n u i j * (mark n v ^ i.val * Complex.exp (v/theta * affine u i j))
      - mark n v ^ i.val * phaseShift n u i j =
      mark n v ^ i.val * phaseShift n u i j * (Complex.exp (v/theta*affine u i j)-1) by ring,
    cancel a]
  ring

end Weyl

end Clock

end Kummer
end FeedbackProof
end
