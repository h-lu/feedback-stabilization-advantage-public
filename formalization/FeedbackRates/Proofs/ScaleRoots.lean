module

public import FeedbackRates.Proofs.ScaleMeasure

/-!
# Bounding one evaluation by another near the closest root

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

theorem eval_prod (P : ℂ[X]) (z : ℂ) :
    ‖P.eval z‖ = ‖P.leadingCoeff‖ * (P.roots.map (fun w => ‖z-w‖)).prod := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots z,norm_mul]
  have v := map_multiset_prod (normHom (α:=ℂ)) (P.roots.map fun w => z-w)
  rw [Multiset.map_map] at v
  rw [show ‖(P.roots.map fun w => z-w).prod‖ = _ from v]
  rfl

theorem eval_near (h : ∀ u ∈ Q.roots, ‖z-w‖ ≤ ‖z-u‖) :
    ‖Q.eval w‖ ≤ 2^Q.natDegree * ‖Q.eval z‖ := by
  have b := Multiset.prod_map_le_prod_map₀ (s:=Q.roots) (fun u => ‖w-u‖) (fun u => 2*‖z-u‖)
    (fun _ _ => norm_nonneg _) (fun u g => by
      have l : ‖w-u‖ ≤ ‖w-z‖ + ‖z-u‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (w-z) (z-u)
      rw [norm_sub_rev w z] at l
      linarith [h u g])
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    ← (IsAlgClosed.splits Q).natDegree_eq_card_roots] at b
  rw [eval_prod,eval_prod Q z, mul_left_comm (2^Q.natDegree)]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

theorem eval_upper (Q : ℂ[X]) (z : ℂ) :
    ‖Q.eval z‖ ≤ Q.mahlerMeasure * (2*max 1 ‖z‖)^Q.natDegree := by
  have b := Multiset.prod_map_le_prod_map₀ (s:=Q.roots) (fun u => ‖z-u‖)
    (fun u => max 1 ‖u‖ * (2 * max 1 ‖z‖)) (fun _ _ => norm_nonneg _) (fun u _ => by
      have a : ‖z‖ ≤ max 1 ‖u‖ * max 1 ‖z‖ := (le_max_right _ _).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      have g : ‖u‖ ≤ max 1 ‖u‖ * max 1 ‖z‖ := (le_max_right _ _).trans
        (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
      linarith [norm_sub_le z u])
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    ← (IsAlgClosed.splits Q).natDegree_eq_card_roots] at b
  rw [eval_prod,mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_assoc]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

end Spectrum
end LogMatrix
end FeedbackProof
end
