module

public import FeedbackRates.Proofs.SieveLocal

/-!
# One pair of cyclic matrices suffices for all powers of a single coordinate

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

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}

def lift (P : ℤ[X]) : ℂ[X] := P.map (Int.castRingHom ℂ)

def kernel (n : ℕ) (z w : A) (c : Fin N) (P : ℤ[X]) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j =>
    aeval ((((c*i).val:A) - (c*j).val) / n) P * cyclic N z w i j

def reading (n : ℕ) (z w : A) (c : Fin N) (P : ℤ[X]) :=
  cyclic N z w⁻¹ * kernel n z w c P

theorem included_aeval (g : G) (x : A) (P : ℤ[X]) :
    included g (aeval x P) = (lift P).eval (included g x) := by
  rw [lift,eval_map,aeval_def,eval₂_eq_sum_range,eval₂_eq_sum_range]
  simp only [map_sum,map_mul,map_pow,algebraMap_int_eq,Int.coe_castRingHom,map_intCast]

theorem reading_at (n : ℕ) (z w : A) (c : Fin N) (P : ℤ[X]) (g : G) :
    conjugate (reading n z w c P) g =
      conjugate (cyclic N z w⁻¹) g *
        response n c (conjugate (cyclic N z w) g) (lift P) := by
  rw [reading,conjugate,Matrix.map_mul]
  congr 1
  ext
  simp only [kernel,response,of_apply,conjugate,Matrix.map_apply,map_mul,included_aeval,
    map_div₀,map_sub,map_natCast,digit,arg]

theorem evaluate (a : (z:ℂ) = primitive N) (p : 0 < N)
    {P : ℤ[X]} (v : w ≠ 0) (b : limitOn (conjugate (cyclic N z w⁻¹) g) B)
    (h : compress (digit c) L S
      (response n c (conjugate (cyclic N z w) g) (lift P) -
        α • conjugate (cyclic N z w) g) ε) :
    acts (digit c) L S (conjugate (reading n z w c P) g) α (N*(B*ε)) := by
  have e := h.left b
  rw [mul_sub,Matrix.mul_smul,invert_at a p v] at e
  rw [reading_at]
  exact e

theorem arguments (d : 0 < n) (p : N = n*b) (c i j : Fin N) :
    ‖arg n (digit c i) (digit c j)‖ ≤ b := by
  rw [arg,digit,digit,norm_div,Complex.norm_natCast,div_le_iff₀' (by positivity : 0 < (n:ℝ))]
  have l : (N:ℝ) = (n:ℝ)*b := by exact_mod_cast p
  have a : ((c*i).val:ℝ) ≤ N := by exact_mod_cast (c*i).isLt.le
  have e : ((c*j).val:ℝ) ≤ N := by exact_mod_cast (c*j).isLt.le
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (c*i).val,Nat.cast_nonneg (α:=ℝ) (c*j).val]

theorem integral (u : 0 < n) {P : ℤ[X]} (d : P.natDegree ≤ L) (a b : ℕ) :
    IsIntegral ℤ ((n:A)^L * aeval (((a:A)-b)/n) P) := by
  rw [aeval_def,eval₂_eq_sum_range,Finset.mul_sum]
  refine IsIntegral.sum _ fun k v => ?_
  have h : k ≤ L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp v)).trans d
  rw [← Nat.sub_add_cancel h,pow_add,mul_assoc,mul_left_comm ((n:A)^k),div_pow,
    mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr u.ne')),algebraMap_int_eq,
    Int.coe_castRingHom]
  exact ((isIntegral_natCast _).pow _).mul ((isIntegral_intCast _).mul
    (((isIntegral_natCast _).sub (isIntegral_natCast _)).pow _))

theorem clears_reading (d : 0 < n) (p : 0 < N) (e : z^N = 1) {q : ℚ}
    (v : w^N = q) (c : Fin N) (P : ℤ[X]) (l : P.natDegree ≤ L) :
    clears (N*(q⁻¹).den*(n^L*(N*q.den))) (reading n z w c P) := by
  have w' : w⁻¹^N = (↑q⁻¹:A) := by rw [inv_pow,v,Rat.cast_inv]
  apply (clears.cyclic_matrix p e (q:=q⁻¹) w').mul
  intro i j
  rw [kernel,of_apply,Nat.cast_mul,Nat.cast_pow,mul_mul_mul_comm]
  exact (integral d l _ _).mul (clears.cyclic_matrix p e v _ _)

end Sieve
end Clock

end Kummer
end FeedbackProof
end
