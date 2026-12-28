module

public import FeedbackRates.Proofs.TorusBezout

/-!
# Polynomial translations along the logarithmic line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

def node (α x : ℝ) : Fin 2 → ℝ := ![exp x,exp (α*x)]

theorem pos (α x : ℝ) (i : Fin 2) : 0 < node α x i := by
  fin_cases i <;> exact Real.exp_pos _

theorem plus (α x y : ℝ) (i : Fin 2) :
    node α (x+y) i = node α x i * node α y i := by
  fin_cases i <;> simp [node,mul_add,Real.exp_add]

def shift (α x : ℝ) : Ring2 →ₐ[ℝ] Ring2 :=
  aeval (fun i => C (node α x i) * X i)

theorem shift_X (α x : ℝ) (i : Fin 2) :
    shift α x (X i) = C (node α x i) * X i := aeval_X _ _

theorem shift_C (α x y : ℝ) : shift α x (C y) = C y := aeval_C _ _

theorem compose (α x y : ℝ) :
    (shift α x).comp (shift α y) = shift α (x+y) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,shift_X,map_mul,shift_C,shift_X,shift_X,plus,map_mul]
  ring

theorem shift_zero (α : ℝ) : shift α 0 = AlgHom.id ℝ Ring2 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [shift_X,node]

def motion (α x : ℝ) : Ring2 ≃ₐ[ℝ] Ring2 :=
  AlgEquiv.ofAlgHom (shift α x) (shift α (-x))
    (by rw [compose,add_neg_cancel,shift_zero]) (by rw [compose,neg_add_cancel,shift_zero])

def slope (α : ℝ) (a : Power) := (a 0:ℝ) + α*a 1

theorem point_value (α x : ℝ) (a : Power) :
    (a.prod fun i l => node α x i ^ l) = exp (slope α a * x) := by
  rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  change exp x ^ a 0 * exp (α*x) ^ a 1 = _
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,slope]
  congr 1
  ring

theorem shift_single (α x : ℝ) (a : Power) (r : ℝ) :
    shift α x (monomial a r) = monomial a (r * exp (slope α a * x)) := by
  rw [shift,aeval_monomial,algebraMap_eq,monomial_eq,← point_value,
    Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two,map_mul,map_pow,mul_pow]
  ring

theorem shift_coeff (α x : ℝ) (p : Ring2) (a : Power) :
    (shift α x p).coeff a = p.coeff a * exp (slope α a * x) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum,coeff_sum]
  simp only [shift_single,coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  rename_i h
  simp [notMem_support_iff.mp h]

theorem shift_box (α x : ℝ) (p : Ring2) : shift α x p ∈ Rect (limits p) := by
  apply rectangle.mpr
  intro i
  apply degreeOf_le_iff.mpr
  intro a h
  rw [mem_support_iff,shift_coeff] at h
  have u : a ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul h)
  exact degreeOf_le_iff.mp (le_refl (degreeOf i p)) _ u

theorem translate (α x y : ℝ) (p : Ring2) (k : ℕ) :
    order w (node α y) k (shift α x p) = order w (node α (x+y)) k p := by
  rw [p.as_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [shift_single,order_single,order_single,point_value,point_value,mul_add,Real.exp_add]
  ring

end Torus
end FeedbackProof
end
