module

public import FeedbackRates.Proofs.HilbertShifts
public import FeedbackRates.Proofs.WeylHeight

/-!
# Quadratic tests without marking a cyclotomic generator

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


def discrepancy (q : Shape ι) (n : ℕ) (r : ι → A) (g f : G) :=
  Clock.test q (fun i => coupling n (r i) g f)

def measured (q : Shape ι) (n : ℕ) (r : ι → A) (g f : G) :=
  conjugate (discrepancy q n r g f) 1

theorem coupling_map (n : ℕ) (a : A) (g f τ : G) :
    (coupling n a g f).map τ = coupling n a (τ*g) (mirror τ*f) := by
  ext
  simp only [coupling,Matrix.map_apply,Matrix.add_apply,transpose_apply,map_add,
    AlgEquiv.mul_apply,mirror_apply,star_star]

theorem observed_at (q : Shape ι) (n : ℕ) (r : ι → A) (g f τ : G) :
    conjugate (discrepancy q n r g f) τ = measured q n r (τ*g) (mirror τ*f) := by
  have e (Z : Matrix (Fin n) (Fin n) A) :
      conjugate Z τ = conjugate (Z.map τ) 1 := by
    ext
    simp only [conjugate,Matrix.map_apply,inc_apply,AlgEquiv.one_apply]
  rw [e,measured,discrepancy,discrepancy]
  simp only [test,Matrix.map_sub _ (map_sub τ),Matrix.map_mul,coupling_map]

theorem ratio_bound (n : ℕ) (j i : Fin n) :
    ‖(n:ℂ) / ((j.val:ℂ)-i.val)‖ ≤ n := by
  by_cases h : j = i
  · simp [h]
  have e : (j.val:ℤ)-i.val ≠ 0 :=
    sub_ne_zero.mpr (fun x => h (Fin.ext (Nat.cast_injective x)))
  have b : (1:ℝ) ≤ |(((j.val:ℤ)-i.val:ℤ):ℝ)|
      := by exact_mod_cast Int.one_le_abs e
  have d : (1:ℝ) ≤ ‖((j.val:ℂ)-i.val)‖ := by
    simpa using b.trans_eq (Complex.norm_intCast ((j.val:ℤ)-i.val)).symm
  rw [norm_div,Complex.norm_natCast]
  exact div_le_self (by positivity) d

theorem kernel_size (p : 0 < n) (h : marked n t r)
    (y : ∀ i, exp |t i| ≤ n) (i : ι) (g : G) :
    limitOn (kernel n (included g (r i))) ((n:ℝ)^3) := by
  intro j l
  rw [kernel,of_apply,norm_mul,div_eq_mul_inv (included g (r i) ^ _),← inv_pow,norm_mul]
  exact (mul_le_mul (ratio_bound _ _ _) (mul_le_mul
    ((Weyl.bounded_powers p h g i j.isLt.le).trans (y _))
    ((Weyl.bounded_inverse p h g i l.isLt.le).trans (y _)) (norm_nonneg _) (Nat.cast_nonneg _))
      (by positivity) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem coupled_size (p : 2 ≤ n) (h : marked n t r)
    (y : ∀ i, exp |t i| ≤ n) (i : ι) (g f : G) :
    limitOn (conjugate (coupling n (r i) g f) 1) ((n:ℝ)^4) := by
  rw [coupling_one]
  intro j l
  rw [Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  rw [conjTranspose_apply,norm_star]
  refine (add_le_add (kernel_size (by omega) h y i g j l)
    (kernel_size (by omega) h y i f l j)).trans ?_
  rw [← two_mul,pow_succ (n:ℝ) 3,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast p) (by positivity)

end Hilbert
end Kummer
end FeedbackProof
end
