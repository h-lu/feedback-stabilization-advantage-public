module

public import FeedbackRates.Proofs.ClusterDepth

/-!
# A weighted product estimate at each root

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

theorem derivative_value (h : P.roots = w ::ₘ s) :
    ‖(derivative P).eval w‖ = ‖P.leadingCoeff‖ * (s.map (fun b => ‖w-b‖)).prod := by
  have f : P = (X - C w) * (C P.leadingCoeff * (s.map fun b => X - C b).prod) := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots,h,Multiset.map_cons,Multiset.prod_cons]
    ring
  have e : (derivative P).eval w = P.leadingCoeff * (s.map (fun b => w-b)).prod := by
    conv_lhs => rw [f,derivative_mul,derivative_X_sub_C]
    simp [eval_multiset_prod,Multiset.map_map]
  rw [e,norm_mul]
  have b := map_multiset_prod (normHom (α:=ℂ)) (s.map (fun u => w-u))
  rw [Multiset.map_map] at b
  exact congrArg (‖P.leadingCoeff‖ * ·) b

theorem partial_bound (k : 0 < K) (z w : ℂ) (s : Multiset ℂ) :
    (s.map (fun b => ‖w-b‖)).prod ≤
      ((2*scale w)^s.card * (s.map scale).prod) * exp (-(depth K z w/K * total K z s)) := by
  induction s using Multiset.induction_on with
  | empty => simp [total_empty]
  | cons u s ih =>
    have a := mul_le_mul (pair_bound k z w u) ih
      (Multiset.prod_map_nonneg (fun _ _ => norm_nonneg _))
      ((norm_nonneg _).trans (pair_bound k z w u))
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Multiset.map_cons,
      Multiset.prod_cons,total_cons,mul_add,neg_add,Real.exp_add,pow_succ]
    apply a.trans
    exact le_of_eq (by ring)

theorem derivative_budget (k : 0 < K) (z : ℂ) (h : w ∈ P.roots) :
    ‖(derivative P).eval w‖ ≤ factor P w *
      exp (depth K z w - depth K z w / K * total K z P.roots) := by
  obtain ⟨s,b⟩ := Multiset.exists_cons_of_mem h
  have l := partial_bound k z w s
  rw [derivative_value b]
  apply (mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans
  have e : -(depth K z w / K * total K z s) ≤
      depth K z w - depth K z w / K * total K z P.roots := by
    have u := mul_le_mul_of_nonneg_left (depth_le k.le z w)
      (div_nonneg (depth_pos K z w) k.le)
    rw [div_mul_cancel₀ _ k.ne'] at u
    rw [b,total_cons,mul_add]
    linarith
  rw [← mul_assoc]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr e) (Real.exp_pos _).le
    (by have := P.mahlerMeasure_nonneg; unfold factor; positivity)
  rw [factor,mahlerMeasure_eq_leadingCoeff_mul_prod_roots,(IsAlgClosed.splits P).natDegree_eq_card_roots,
    b,Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,pow_succ]
  change _ ≤ ‖P.leadingCoeff‖ * (scale w * (s.map scale).prod) *
    ((2 * scale w) ^ s.card * (2 * scale w))
  have n := Multiset.prod_map_nonneg (s:=s) (f:=scale) (fun a _ => (scale_pos a).le)
  have g : 1 ≤ scale w * (2 * scale w) := one_le_mul_of_one_le_of_one_le
    (scale_ge w) (by linarith [scale_ge w])
  have t := scale_pos w
  apply le_trans (le_mul_of_one_le_right (by positivity) g)
  exact le_of_eq (by ring)

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
