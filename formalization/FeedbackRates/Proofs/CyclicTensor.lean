module

public import FeedbackRates.Proofs.SeriesUniform

/-!
# Tensor powers of the cyclic Cauchy matrix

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

namespace Window
variable {X : Type}

namespace Fourier
open Matrix Estimate
variable [Fintype ι] [DecidableEq ι]

variable {R : Type} [Field R]

def cyclic (n : ℕ) (z r : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ∑ k : Fin n, ((z^i.val)⁻¹ * r * z^j.val)^k.val / (n:R)

def replicate (M : Matrix (Fin n) (Fin n) R) : Matrix (ι → Fin n) (ι → Fin n) R :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

def copies (ι : Type) [Fintype ι] (n : ℕ) (z r : R) :=
  (r^n)^(recenter n (Fintype.card ι)) • replicate (ι:=ι) (cyclic n z r)

omit [Fintype ι] [DecidableEq ι] in
theorem geometric {z r : R} (u : z^n = 1) (v : r^n ≠ 1) (i j : Fin n) :
    cyclic n z r i j = (r^n-1) / ((((z^i.val)⁻¹ * r * z^j.val)-1) * (n:R)) := by
  let t := (z^i.val)⁻¹ * r * z^j.val
  have w : t^n = r^n := by
    dsimp [t]
    rw [mul_pow,mul_pow,inv_pow,pow_right_comm z i.val,pow_right_comm z j.val,
      u,one_pow,one_pow,inv_one,one_mul,mul_one]
  have a : t-1 ≠ 0 := sub_ne_zero.mpr fun e => v (w.symm.trans (by rw [e,one_pow]))
  rw [cyclic,Matrix.of_apply,← Finset.sum_div,← div_div,
    Fin.sum_univ_eq_sum_range (fun k => ((z^i.val)⁻¹ * r * z^j.val)^k) n]
  rw [← w,← geom_sum_mul,mul_div_cancel_right₀ _ a]

theorem formula (n : ℕ) (z r : A) (i j : ι → Fin n) :
    replicate (cyclic n z r) i j =
      ∑ x, (char z x i)⁻¹ / (Fintype.card (ι → Fin n):A) * r^(series id x) * char z x j := by
  classical
  simp only [replicate,cyclic,Matrix.of_apply]
  rw [Fintype.prod_sum (fun k (x : Fin n) =>
    ((z^(i k).val)⁻¹ * r * z^(j k).val)^x.val / (n:A))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [char_even z x i, char_even z x j]
  simp only [mul_pow,inv_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_inv_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,series,id_eq,char]
  ring

theorem copies_eq (u : IsPrimitiveRoot z n) (p : 0 < n) (r : A) :
    ordinary (basis ι u p) id r = copies ι n z r := by
  apply Matrix.ext
  intro i j
  rw [ordinary,Coordinates.operator,Matrix.mul_apply,copies,Matrix.smul_apply,smul_eq_mul,
    formula,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [basis,Matrix.of_apply]
  ring

omit [DecidableEq ι] in
theorem copies_map (n : ℕ) (z r : A) (g : G) :
    conjugate (copies ι n z r) g = copies ι n (included g z) (included g r) := by
  ext i j
  simp only [conjugate,copies,replicate,cyclic,Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.of_apply,map_mul,map_prod,map_sum,map_zpow₀,map_pow,map_inv₀,
    map_div₀,map_natCast]

end Fourier

end Window

end Kummer
end FeedbackProof
end
