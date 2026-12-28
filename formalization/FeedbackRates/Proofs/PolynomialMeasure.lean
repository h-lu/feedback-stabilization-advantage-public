module

public import FeedbackRates.Proofs.AllRootGap

/-!
# Multiplicative lower bounds for integer polynomials in an exceptional ratio

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

open Polynomial
open scoped IntermediateField ComplexConjugate NNReal
variable {α β : ℝ} {p : ℤ[X]} {z w : ℂ}
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem real_as_complex (p : ℤ[X]) (α : ℝ) :
    |aeval α p| = ‖(overC p).eval (α:ℂ)‖ := by
  let j := IsScalarTower.toAlgHom ℤ ℝ ℂ
  have v := aeval_algHom_apply j α p
  change aeval (α:ℂ) p = ((aeval α p:ℝ):ℂ) at v
  rw [overC,eval_map,← aeval_def,v,Complex.norm_real,Real.norm_eq_abs]

theorem value_bound (e : p ≠ 0) (d : p.natDegree ≤ D) (α : ℝ) (b : 0 ≤ B) (l : B ≤ 1)
    (g : ∀ {z : ℂ}, aeval z p = 0 → B ≤ ‖(α:ℂ)-z‖) :
    B^D ≤ |aeval α p| := by
  let s := (overC p).roots
  have u := IsAlgClosed.splits (overC p)
  have m : s.card ≤ D := by
    rw [show s = (overC p).roots from rfl,← u.natDegree_eq_card_roots]
    exact natDegree_map_le.trans d
  have n := Multiset.prod_map_le_prod_map₀ (s:=s) (fun _ => B) (fun z => ‖(α:ℂ)-z‖)
    (fun _ _ => b) (fun z h => g (by
      have t := (mem_roots (over_ne e)).mp h
      rwa [IsRoot.def,overC,eval_map,← aeval_def] at t))
  rw [Multiset.map_const',Multiset.prod_replicate] at n
  have t := map_multiset_prod (normHom (α:=ℂ))
    (s.map fun z => (α:ℂ)-z)
  rw [Multiset.map_map] at t
  rw [real_as_complex,u.eval_eq_prod_roots,norm_mul,lead]
  apply (pow_le_pow_of_le_one b l m).trans
  apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) (leading_lower e))
  exact n.trans_eq t.symm

def poly_measure (α : ℝ) :=
  ∀ D : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ p : ℤ[X], p ≠ 0 → p.natDegree ≤ D →
    ∀ {H : ℝ}, bounded p H → exp (-(M*(1+log H))) ≤ |aeval α p|

theorem poly_of_separated (i : Torus.separated α) : poly_measure α := by
  intro D
  obtain ⟨M,u,g⟩ := uniform_distance i D
  refine ⟨(D+1:ℝ)*M*4,by positivity,?_⟩
  intro p n d H h
  have l := (leading_lower n).trans (h _)
  have t := Real.log_nonneg l
  have m := Real.log_nonneg (by nlinarith : 1 ≤ 4*H^2)
  have b := value_bound n d α (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (g p n d h)
  rw [← Real.exp_nat_mul] at b
  apply le_trans _ b
  rw [Real.exp_le_exp,mul_neg,neg_le_neg_iff]
  have r : 1+log (4*H^2) ≤ 4*(1+log H) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  nlinarith [mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (D:ℝ)*M)]

open LogTest

theorem exception_polynomial (q : Query) (h : queryData q) (e : exceptionAt q) :
    poly_measure (log (rat q.2.2.1) / log (rat q.1)) ∧
    poly_measure (log (rat q.1) / log (rat q.2.1)) := by
  obtain ⟨i,j,_⟩ := necessary q h e
  obtain ⟨x,y,u,v⟩ := h
  have ax := Real.log_pos (by exact_mod_cast x : (1:ℝ) < rat q.1)
  have ay := Real.log_pos (by exact_mod_cast y : (1:ℝ) < rat q.2.1)
  constructor
  · apply poly_of_separated
    refine Torus.fixed_degree ay.ne' j.irrational i.irrational (rational_log x) (rational_log y) ?_ ?_
    · rw [div_mul_cancel₀ _ ax.ne']
      exact rational_log u
    rw [show log (rat q.2.2.1)/log (rat q.1) = log (rat q.2.2.2)/log (rat q.2.1) from e.1,
      div_mul_cancel₀ _ ay.ne']
    exact rational_log v
  apply poly_of_separated
  have av := Real.log_pos (by exact_mod_cast v : (1:ℝ) < rat q.2.2.2)
  have t : log (rat q.2.2.1)/log (rat q.1) = log (rat q.2.2.2)/log (rat q.2.1) := e.1
  rw [t] at i
  refine Torus.fixed_degree ay.ne' i.irrational j.irrational (rational_log v) (rational_log y) ?_ ?_
  · rw [(alternate x y v).mpr t,div_mul_cancel₀ _ av.ne']
    exact rational_log u
  rw [div_mul_cancel₀ _ ay.ne']
  exact rational_log x

end LogMatrix
end FeedbackProof
end
