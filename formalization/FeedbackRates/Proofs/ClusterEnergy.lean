module

public import FeedbackRates.Proofs.ClusterDerivative

/-!
# The integer resultant controls the square of the total depth

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

theorem derivative_net (k : 0 < K) (z : ℂ) (P : ℂ[X]) (s : Multiset ℂ)
    (g : s ≤ P.roots) :
    (s.map (fun w => ‖(derivative P).eval w‖)).prod ≤ (s.map (factor P)).prod *
      exp (total K z s - total K z s / K * total K z P.roots) := by
  induction s using Multiset.induction_on with
  | empty => simp [total_empty]
  | cons w s ih =>
    have l := derivative_budget k z (P:=P)
      (Multiset.mem_of_le g (Multiset.mem_cons_self w s))
    have j := mul_le_mul l (ih ((Multiset.le_cons_self s w).trans g))
      (Multiset.prod_map_nonneg (fun _ _ => norm_nonneg _)) ((norm_nonneg _).trans l)
    simp only [Multiset.map_cons,Multiset.prod_cons,total_cons]
    rw [add_div,add_mul,add_sub_add_comm,Real.exp_add]
    exact j.trans (le_of_eq (by ring))

theorem discriminant (k : 0 < K) (z : ℂ) (P : ℂ[X]) (m : 1 ≤ ‖P.leadingCoeff‖) :
    ‖P.resultant (derivative P)‖ ≤
      2^(P.natDegree*P.natDegree)*P.mahlerMeasure^P.natDegree*P.mahlerMeasure^P.natDegree *
      exp (total K z P.roots - total K z P.roots / K * total K z P.roots) := by
  rw [resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),norm_mul,norm_pow,
    ← root_factors,mul_assoc]
  have b := map_multiset_prod (normHom (α:=ℂ)) (P.roots.map (fun w => (derivative P).eval w))
  rw [Multiset.map_map] at b
  have t := (natDegree_derivative_le P).trans (Nat.sub_le _ _)
  exact mul_le_mul (pow_le_pow_right₀ m t)
    (b.trans_le (derivative_net k z P _ le_rfl)) (norm_nonneg _) (by positivity)

theorem leading (e : p ≠ 0) : 1 ≤ ‖(overC p).leadingCoeff‖ := by
  rw [overC,leadingCoeff_map_of_injective cinj,algebraMap_int_eq,eq_intCast,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (mt leadingCoeff_eq_zero.mp e)

theorem energy (k : 0 < K) (z : ℂ) (e : Irreducible p) (u : p.natDegree ≠ 0) :
    total K z (overC p).roots ^ 2 ≤ K * (total K z (overC p).roots + price p p) := by
  have y : ¬ p ∣ derivative p := by
    intro h
    have v := natDegree_le_of_dvd h (derivative_ne_zero.mpr u)
    rw [natDegree_derivative] at v
    omega
  have h : 1 ≤ ‖(overC p).resultant (derivative (overC p))‖ := by
    rw [overC,derivative_map]
    exact resultant_norm (resultant_nonzero e u y)
  have g := h.trans (discriminant k z _ (leading e.ne_zero))
  rw [degree_over] at g
  have v := g.trans (mul_le_mul_of_nonneg_right (price.majorant e.ne_zero e.ne_zero)
    (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.one_le_exp_iff] at v
  rw [← mul_div_right_comm] at v
  rw [sq,mul_comm K,← div_le_iff₀ k]
  linarith

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
