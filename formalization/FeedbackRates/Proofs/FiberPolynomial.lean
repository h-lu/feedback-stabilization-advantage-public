module

public import FeedbackRates.Proofs.FiberCenter
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Distinct logarithm branches detect every nonzero scalar polynomial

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

open Hilbert
variable {t : ι → ℝ} {R : ℕ → ι → A} {z u : ℂ}

variable {W : ℕ → ℝ} {s : ι → ℤ}

theorem branch_injective (x : ℝ) : Function.Injective (Hilbert.line x) := by
  intro i j h
  exact Int.cast_injective (α:=ℂ) (mul_left_cancel₀ theta_ne (add_left_cancel h))

theorem branch_witness (t : ι → ℝ) {p : MvPolynomial ι ℂ} (e : p ≠ 0) :
    ∃ s : ι → ℤ, MvPolynomial.eval (branch t s) p ≠ 0 := by
  by_contra! w
  apply e
  apply MvPolynomial.funext_set (fun i => Set.range (Hilbert.line (t i)))
    (fun i => Set.infinite_range_of_injective (branch_injective _))
  intro x h
  choose s b using fun i => h i (mem_univ i)
  rw [map_zero,← (show branch t s = x from funext b)]
  exact w s

def integral (a : ℤ) : Data := fun _ => diagonal fun _ => (a:A)

theorem integral_seen (n : ℕ) (g : G) (a : ℤ) : coeff n g (integral a) = scalarMatrix n a := by
  ext i j
  by_cases h : i = j
  · simp [coeff,integral,conjugate,scalarMatrix,h]
  simp [coeff,integral,conjugate,scalarMatrix,h]

theorem integral_ok (a : ℤ) : admissible (integral a) := by
  refine ⟨⟨1,by norm_num,?_⟩,fun n g f _ =>
    (integral_seen n (g*f) a).trans (integral_seen n g a).symm⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖(a:ℂ)‖)] with n v
  rw [one_mul]
  refine ⟨⟨1,by norm_num,by simp,?_⟩,?_⟩
  · intro i j
    by_cases h : i = j
    · simpa [integral,h] using (isIntegral_intCast (R:=ℤ) (B:=A) a)
    simp [integral,h,isIntegral_zero]
  intro g
  change limitOn (coeff n g (integral a)) _
  rw [integral_seen]
  intro i j
  by_cases h : i = j
  · simpa [scalarMatrix,h] using v.trans (exp_covers _)
  simp [scalarMatrix,h,(Real.exp_pos _).le]

def represents (P : Expr ι) (p : MvPolynomial ι ℂ) :=
  P.ready admissible ∧ ∀ (n : ℕ) [NeZero n] (g : G) (t : ι → ℝ) (s : ι → ℤ),
    evaluate n g t 0 s P = scalarMatrix n (MvPolynomial.eval (branch t s) p)

theorem representative (p : MvPolynomial ι ℤ) :
    ∃ P : Expr ι, represents P (MvPolynomial.map (Int.castRingHom ℂ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨.fixed (integral a),integral_ok a,fun n _ g t s => ?_⟩
    simpa only [evaluate,Expr.eval,MvPolynomial.map_C,MvPolynomial.eval_C,
      Int.coe_castRingHom] using integral_seen n g a
  | add p q h j =>
    obtain ⟨P,a,b⟩ := h
    obtain ⟨Q,c,d⟩ := j
    refine ⟨.add P Q,⟨a,c⟩,fun n _ g t s => ?_⟩
    change evaluate n g t 0 s P + evaluate n g t 0 s Q = _
    rw [b,d,map_add,map_add,scalarMatrix,scalarMatrix,Matrix.diagonal_add]
    rfl
  | mul_X p i h =>
    obtain ⟨P,a,b⟩ := h
    refine ⟨.mul P (centered i),⟨a,centered_ready _⟩,fun n _ g t s => ?_⟩
    change evaluate n g t 0 s P * evaluate n g t 0 s (centered i) = _
    rw [b,centered_zero,map_mul,MvPolynomial.map_X,map_mul,MvPolynomial.eval_X,
      scalarMatrix,scalarMatrix,Matrix.diagonal_mul_diagonal]
    rfl

theorem nonzero_witness {p : MvPolynomial ι ℤ} (e : p ≠ 0) (t : ι → ℝ) :
    ∃ s : ι → ℤ, MvPolynomial.eval (branch t s) (MvPolynomial.map (Int.castRingHom ℂ) p) ≠ 0 := by
  apply branch_witness
  exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (Int.cast_injective (α:=ℂ)))).mpr e

end Transfer
end Kummer
end FeedbackProof
end
