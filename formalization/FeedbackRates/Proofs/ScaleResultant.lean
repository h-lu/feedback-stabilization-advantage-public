module

public import FeedbackRates.Proofs.ScaleRoots

/-!
# A two-polynomial inequality from the integer resultant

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

def factor (Q : ℂ[X]) (w : ℂ) :=
  Q.mahlerMeasure * (2*max 1 ‖w‖)^Q.natDegree

theorem root_factors (P Q : ℂ[X]) :
    ‖P.leadingCoeff‖ ^ Q.natDegree * (P.roots.map (factor Q)).prod =
    2 ^ (P.natDegree * Q.natDegree) * P.mahlerMeasure ^ Q.natDegree *
      Q.mahlerMeasure ^ P.natDegree := by
  unfold factor
  simp_rw [mul_pow]
  rw [Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.map_const',Multiset.map_const',
    Multiset.prod_replicate,Multiset.prod_replicate,← (IsAlgClosed.splits P).natDegree_eq_card_roots,
    mahlerMeasure_eq_leadingCoeff_mul_prod_roots P,mul_pow,← Multiset.prod_map_pow,
    ← pow_mul,mul_comm Q.natDegree P.natDegree]
  ring

theorem eval_factors (h : 1 ≤ Q.mahlerMeasure) (r : w ∈ P.roots)
    (s : ∀ u ∈ Q.roots, ‖z-w‖ ≤ ‖z-u‖) :
    (P.roots.map (fun u => ‖Q.eval u‖)).prod ≤ (P.roots.map (factor Q)).prod * ‖Q.eval z‖ := by
  obtain ⟨l,e⟩ := Multiset.exists_cons_of_mem r
  have b := Multiset.prod_map_le_prod_map₀ (s:=l)
    (fun u => ‖Q.eval u‖) (factor Q) (fun _ _ => norm_nonneg _) (fun u _ => eval_upper Q u)
  have v : 2^Q.natDegree ≤ factor Q w := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h)
    exact pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) _
  have y := (eval_near s).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  rw [e,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
    mul_right_comm (factor Q w)]
  exact mul_le_mul y b (Multiset.prod_map_nonneg (fun _ _ => norm_nonneg _))
    ((norm_nonneg _).trans y)

theorem resultant_estimate (h : 1 ≤ Q.mahlerMeasure) (r : w ∈ P.roots)
    (s : ∀ u ∈ Q.roots, ‖z-w‖ ≤ ‖z-u‖) :
    ‖P.resultant Q‖ ≤ 2^(P.natDegree*Q.natDegree)*P.mahlerMeasure^Q.natDegree*
      Q.mahlerMeasure^P.natDegree*‖Q.eval z‖ := by
  rw [resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    norm_mul,norm_pow,← root_factors,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b := map_multiset_prod (normHom (α:=ℂ)) (P.roots.map Q.eval)
  rw [Multiset.map_map] at b
  exact b.trans_le (eval_factors h r s)

end Spectrum
end LogMatrix
end FeedbackProof
end
