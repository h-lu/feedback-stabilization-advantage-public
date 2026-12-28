module

public import FeedbackRates.Proofs.ClusterDepth

/-!
# The Mahler measure on a small disk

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

def disk (K : ℝ) (z : ℂ) := C (exp (-K) : ℂ) * X + C z

theorem disk_factor (K : ℝ) (z w : ℂ) :
    ((X-C w).comp (disk K z)).mahlerMeasure = max (exp (-K)) ‖z-w‖ := by
  rw [sub_comp,X_comp,C_comp,disk,add_sub_assoc,← map_sub,mahlerMeasure_C_mul_X_add_C,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem disk_norm (K : ℝ) (z : ℂ) (P : ℂ[X]) :
    (P.comp (disk K z)).mahlerMeasure =
      ‖P.leadingCoeff‖ * (P.roots.map (fun w => max (exp (-K)) ‖z-w‖)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots,mul_comp,C_comp,
    mahlerMeasure_mul,mahlerMeasure_const]
  congr 1
  change (compRingHom (disk K z) (P.roots.map fun w => X-C w).prod).mahlerMeasure = _
  rw [map_multiset_prod,prod_mahlerMeasure_eq_mahlerMeasure_prod,
    Multiset.map_map,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro w _
  exact disk_factor K z w

theorem total_bounds (K : ℝ) (z : ℂ) (s : Multiset ℂ) :
    exp (-total K z s) ≤ (s.map (fun w => max (exp (-K)) ‖z-w‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [total_empty]
  | cons a s ih =>
    rw [total_cons,neg_add,Real.exp_add,exp_depth,Multiset.map_cons,Multiset.prod_cons]
    exact mul_le_mul (min_le_right _ _) ih (Real.exp_pos _).le (by positivity)

theorem disk_lower (e : p ≠ 0) (K : ℝ) (z : ℂ) :
    exp (-total K z (overC p).roots) ≤ ((overC p).comp (disk K z)).mahlerMeasure := by
  rw [disk_norm]
  have h := total_bounds K z (overC p).roots
  exact h.trans (le_mul_of_one_le_left ((Real.exp_pos _).le.trans h)
    (by rw [overC,leadingCoeff_map_of_injective cinj,algebraMap_int_eq,eq_intCast,Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs (mt leadingCoeff_eq_zero.mp e)))

theorem eval_to_disk (P : ℂ[X]) (K : ℝ) (z : ℂ) :
    ‖P.eval z‖ ≤ (P.comp (disk K z)).mahlerMeasure := by
  rw [eval_prod,disk_norm]
  exact mul_le_mul_of_nonneg_left
    (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_right _ _))
    (norm_nonneg _)

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
