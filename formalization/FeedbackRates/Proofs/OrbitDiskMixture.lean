module

public import FeedbackRates.Proofs.OrbitDiskCenter
public import FeedbackRates.Proofs.GlobalJetCriterion

/-!
# Mixing polynomial matrices with algebraic weights

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}


open LogMatrix.GlobalJet (trunc trunc_tail)
variable {μ : Type} [Fintype μ] {U V σ R : ℝ} {j b : ℕ}
variable {F : μ → Matrix ι κ A[X]} {c : μ → A} {t : μ → ℂ}

def mix (F : μ → Matrix ι κ A[X]) (c : μ → A) :=
  Matrix.of fun i j => ∑ u, C (c u) * F u i j

def combine (F : μ → Matrix ι κ A[X]) (g : G) (z : ℂ) (t : μ → ℂ) :=
  Matrix.of fun i j => ∑ u, t u * view (F u) g z i j

theorem view_mix (F : μ → Matrix ι κ A[X]) (c : μ → A) (g : G) (z : ℂ) :
    view (mix F c) g z = combine F g z (included g ∘ c) := by
  ext i j
  simp only [combine,of_apply,view,map_apply,mix,map_sum,map_mul,Function.comp_apply]
  simp only [read_as,Polynomial.map_C,eval_C]
  rfl

theorem sum_size {u : μ → ℂ} (m : (Fintype.card μ:ℝ) ≤ exp V)
    (a : ∀ i, ‖u i‖ ≤ exp B) : ‖∑ i, u i‖ ≤ exp (V+B) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (exp B)
    (fun i _ => a i)).trans ?_)
  rw [Finset.card_univ,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right m (Real.exp_pos _).le

theorem mix_bound (a : ∀ i, controlled (F i) D H) (e : ∀ i, IsIntegral ℤ (c i))
    (m : (Fintype.card μ:ℝ) ≤ exp V)
    (h : ∀ g i, ‖included g (c i)‖ ≤ exp U) :
    controlled (mix F c) D (V+(U+H)) := by
  refine ⟨fun i j => ?_,fun i j => ?_,fun g i j k => ?_⟩
  · intro k
    rw [mix,of_apply,finsetSum_coeff]
    refine IsIntegral.sum _ fun u _ => ?_
    rw [coeff_C_mul]
    exact (e u).mul ((a u).1 i j k)
  · exact natDegree_sum_le_of_forall_le _ _ fun u _ =>
      (natDegree_C_mul_le _ _).trans ((a u).2.1 i j)
  rw [mix,of_apply,finsetSum_coeff,map_sum]
  apply sum_size m
  intro u
  rw [coeff_C_mul,map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (h g u) ((a u).2.2 g i j k) (norm_nonneg _) (Real.exp_pos _).le

theorem combine_bound {M : μ → Matrix ι κ ℂ} (a : ∀ i, Estimate.bounded (M i) Y)
    (m : (Fintype.card μ:ℝ) ≤ exp V) (h : ∀ i, ‖t i‖ ≤ exp U) (i j) :
    ‖∑ u, t u * M u i j‖ ≤ exp (V+(U+Y)) := by
  apply sum_size m
  intro u
  rw [norm_mul,Real.exp_add]
  exact mul_le_mul (h u) (a u i j) (norm_nonneg _) (Real.exp_pos _).le
end Kummer.OrbitDisk
end FeedbackProof
end
