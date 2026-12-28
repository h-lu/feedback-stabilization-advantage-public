module

public import FeedbackRates.Proofs.TorusArithmetic

/-!
# Separating torus characters on sets not confined to a line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

/-- A finite set of logarithm pairs separates all nonconstant Laurent
characters in the indicated box. -/
def separates (s t : ι → ℝ) (D : ℕ) :=
  ∀ a b : Power, (∀ i, a i ≤ D) → (∀ i, b i ≤ D) → a ≠ b →
    Function.Injective (fun j =>
      ((a 0 : ℝ) - b 0) * s j + ((a 1 : ℝ) - b 1) * t j)

def point (x y : ℝ) : Fin 2 → ℝ := ![exp x,exp y]

theorem value (x y : ℝ) (a : Power) :
    (a.prod fun i n => point x y i ^ n) = exp ((a 0:ℝ) * x + a 1 * y) := by
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [point, Real.exp_add, Real.exp_nat_mul]

theorem moved (p : Ring2) (α x u v : ℝ) :
    aeval (point u v) (shift α x p) = aeval (point (x+u) (α*x+v)) p := by
  rw [p.as_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [shift_single, aeval_monomial, aeval_monomial, value, value,
    Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply, mul_assoc,
    ← Real.exp_add, slope]
  congr 2
  ring

theorem pair (h : p ≠ 0) (e : aeval (point x y) p = 0) :
    ∃ a ∈ p.support, ∃ b ∈ p.support, a ≠ b := by
  obtain ⟨a,u⟩ := support_nonempty.mpr h
  refine ⟨a,u,?_⟩
  by_contra! z
  have k : p.support = {a} := by
    ext i
    exact ⟨fun b => Finset.mem_singleton.mpr (z _ b).symm,
      fun b => (Finset.mem_singleton.mp b).symm ▸ u⟩
  rw [p.as_sum,k,Finset.sum_singleton,aeval_monomial,value] at e
  exact (mul_ne_zero (mem_support_iff.mp u) (Real.exp_pos _).ne') e

theorem apart (h : separates s t D) {ρ : ι → ℝ} (e : ∀ i, ρ i*s i = t i)
    (B : p ∈ Box D) (n : p ≠ 0) (z : aeval (point x y) p = 0)
    {i j : ι} (l : Associated (shift (ρ i) (-(s i)) p) (shift (ρ j) (-(s j)) p)) :
    i = j := by
  obtain ⟨a,u,b,v,k⟩ := pair n z
  obtain ⟨w,U⟩ := l
  have f (c : Power) (a : c ∈ p.support) :
      exp (slope (ρ j) c * (-(s j)) - slope (ρ i) c * (-(s i))) = w.val.coeff 0 := by
    rw [Real.exp_sub,div_eq_iff (Real.exp_pos _).ne']
    apply mul_left_cancel₀ (mem_support_iff.mp a)
    have r := congrArg (fun g : Ring2 => g.coeff c) U
    rw [mul_comm,unit_constant w.isUnit] at r
    change (C (w.val.coeff 0) * shift (ρ i) (-s i) p).coeff c = _ at r
    rw [coeff_C_mul,shift_coeff,shift_coeff] at r
    linarith
  have r := Real.exp_injective ((f a u).trans (f b v).symm)
  apply h a b (fun i => degreeOf_le_iff.mp (degree_bound (i:=i) B) a u)
    (fun i => degreeOf_le_iff.mp (degree_bound (i:=i) B) b v) k
  dsimp [slope] at r ⊢
  rw [← e i, ← e j]
  linarith

theorem avoid_one [Fintype ι] (h : separates s t D)
    {ρ : ι → ℝ} (e : ∀ i, ρ i*s i = t i)
    (n : p ≠ 0) (d : size p < Fintype.card ι)
    (B : g ∈ Box D) (j : Irreducible g) (z : aeval (point x y) g = 0) :
    ∃ i, ¬g ∣ shift (ρ i) (s i) p := by
  by_contra! w
  let f i := shift (ρ i) (-s i) g
  have l (i) : Irreducible (f i) := j.map (motion (ρ i) (-s i))
  have r (a b) (u : Associated (f a) (f b)) : a = b := apart h e B j.ne_zero z u
  refine d.not_ge ?_
  rw [← Finset.card_univ]
  apply count_factors l r _ n
  intro i _
  have k := map_dvd (shift (ρ i) (-s i)) (w i)
  rw [← AlgHom.comp_apply,compose,neg_add_cancel,shift_zero,AlgHom.id_apply] at k
  exact k

end Torus.SixGap
end FeedbackProof
end
