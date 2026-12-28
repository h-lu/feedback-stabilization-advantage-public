module

public import FeedbackRates.Proofs.SeriesDefect

/-!
# Fourier coordinates on a product of finite cyclic groups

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

def char (z : A) (x y : ι → Fin n) := ∏ i, (z^(x i).val)^(y i).val

omit [DecidableEq ι] in
theorem char_even (z : A) (x y : ι → Fin n) : char z x y = char z y x := by
  exact Finset.prod_congr rfl fun _ _ => pow_right_comm _ _ _

omit [DecidableEq ι] in
theorem char_add (h : z^n = 1) (x y b : ι → Fin n) :
    char z x (y+b) = char z x y * char z x b := by
  unfold char
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.add_apply,Fin.val_add,power_reduction (show (z^(x i).val)^n = 1 by
    rw [pow_right_comm,h,one_pow]),pow_add]

theorem char_unit [NeZero n] (z : A) (x : ι → Fin n) (j : ι) :
    char z x (fun i => if i = j then (1:Fin n) else 0) = z^((x j).val) ∨ n = 1 := by
  by_cases e : n = 1
  · exact Or.inr e
  left
  have h : 1 < n := by have := NeZero.pos n; omega
  have w (i : ι) :
      (z^(x i).val)^((if i = j then (1:Fin n) else 0).val) =
      if i = j then z^(x i).val else 1 := by
    split
    · rw [Fin.val_one',Nat.mod_eq_of_lt h,pow_one]
    simp
  simp only [char,w,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

omit [DecidableEq ι] in
theorem char_norm (u : IsPrimitiveRoot z n) (p : 0 < n)
    (g : G) (x y : ι → Fin n) : ‖included g (char z x y)‖ = 1 := by
  have e : ‖included g z‖ = 1 := (u.map_of_injective (included g).injective).norm'_eq_one p.ne'
  simp [char,map_prod,norm_prod,norm_pow,e]

omit [DecidableEq ι] in
theorem law (u : IsPrimitiveRoot z n) (x y : Fin n) :
    ∑ j : Fin n, (z^x.val)^j.val * ((z^y.val)^j.val)⁻¹ =
      if x = y then (n:A) else 0 := by
  have p : 0 < n := Nat.zero_lt_of_lt x.isLt
  have h := root_orthogonal u p x.val y
  rw [← Fin.sum_univ_eq_sum_range _ n,
    show (⟨x.val%n,Nat.mod_lt _ p⟩:Fin n) = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)] at h
  simpa only [mul_pow,inv_pow] using h

theorem orthogonality (u : IsPrimitiveRoot z n) (x y : ι → Fin n) :
    ∑ t, char z x t * (char z y t)⁻¹ =
      if x = y then (Fintype.card (ι → Fin n):A) else 0 := by
  have k := Fintype.prod_sum (fun i (j : Fin n) =>
    (z^(x i).val)^j.val * ((z^(y i).val)^j.val)⁻¹)
  simp only [law u,Finset.prod_mul_distrib,Finset.prod_inv_distrib] at k
  unfold char
  rw [← k]
  by_cases e : x = y
  · subst y
    simp
  rw [ite_eq_right e,Finset.prod_eq_zero_iff]
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  exact ⟨i,Finset.mem_univ _,ite_eq_right h⟩

def basis (ι : Type) [Fintype ι] [DecidableEq ι] (u : IsPrimitiveRoot z n)
    (p : 0 < n) : Coordinates (ι → Fin n) where
  rows := Matrix.of (char z)
  cols := Matrix.of fun t y => (char z y t)⁻¹ / (Fintype.card (ι → Fin n):A)
  dual := by
    have v : (Fintype.card (ι → Fin n):A) ≠ 0 := by
      rw [Fintype.card_fun,Fintype.card_fin]
      exact_mod_cast (Nat.pow_pos p).ne'
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,Matrix.of_apply,← mul_div_assoc,← Finset.sum_div,
      orthogonality u,Matrix.one_apply]
    split
    · exact div_self v
    exact zero_div _

theorem orth (u : IsPrimitiveRoot z n) (p : 0 < n) :
    orthogonal (basis ι u p) := by
  intro g
  have v : (0:ℝ) < Fintype.card (ι → Fin n) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    positivity
  refine ⟨(log (Fintype.card (ι → Fin n))) / 2,?_⟩
  unfold balanced
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_log v]
  ext i j
  have w := congrArg (included g) (orthogonality u i j)
  simp only [map_sum,map_mul,map_inv₀,Complex.inv_eq_conj (char_norm u p g _ _)] at w
  simp only [Matrix.mul_apply,conjugate,basis,Matrix.map_apply,Matrix.of_apply,
    Matrix.conjTranspose_apply,Complex.star_def,w,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp

end Fourier

end Window

end Kummer
end FeedbackProof
end
