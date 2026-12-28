module

public import FeedbackRates.Proofs.OrbitDiskRank

/-!
# Analytic variation at every embedding of the coefficient field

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

open Cluster

def controlled (T : Matrix ι κ A[X]) (D : ℕ) (H : ℝ) : Prop :=
  (∀ i j, entire (T i j)) ∧ (∀ i j, (T i j).natDegree ≤ D) ∧
    ∀ (g : G) i j k, ‖included g ((T i j).coeff k)‖ ≤ exp H

variable {P : ℂ[X]} {T : Matrix ι κ A[X]}

theorem local_size (a : ∀ i, ‖P.coeff i‖ ≤ exp H) (b : P.natDegree ≤ D)
    (u : ‖w‖ ≤ exp |x|) : ‖P.eval w‖ ≤ exp (charge x H D) := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (exp H * exp (D*|x|)) (fun i k => ?_)).trans ?_)
  · rw [norm_mul,norm_pow]
    apply mul_le_mul (a i) _ (by positivity) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (norm_nonneg _) u i).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.le_of_lt_succ
      (Finset.mem_range.mp k)).trans b)) (abs_nonneg _)
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp,charge]
  linarith only [(Nat.cast_le (α:=ℝ)).mpr b,Nat.cast_nonneg (α:=ℝ) D]

theorem variation (a : ∀ i, ‖P.coeff i‖ ≤ exp H) (b : P.natDegree ≤ D)
    (u : ‖w-x‖ ≤ 1) :
    ‖P.eval w - P.eval (x:ℂ)‖ ≤ exp (charge x H D)*‖w-x‖ := by
  have e : ‖(x:ℂ)‖ ≤ exp |x| := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |x|]
  have f : ‖w‖ ≤ exp |x| :=
    (show ‖w‖ ≤ ‖w-x‖+‖(x:ℂ)‖ by simpa using norm_add_le (w-x) (x:ℂ)).trans
      (by simp only [Complex.norm_real,Real.norm_eq_abs]; linarith [Real.add_one_le_exp |x|])
  rw [eval_eq_sum_range,eval_eq_sum_range,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (exp H * (exp (D*(|x|+1))*‖w-x‖)) (fun i h => ?_)).trans ?_)
  · rw [← mul_sub,norm_mul]
    have hi := (Nat.le_of_lt_succ (Finset.mem_range.mp h)).trans b
    exact mul_le_mul (a i) ((Cluster.powers f e (abs_nonneg x) i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hi) (by positivity))) (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc (exp H),← mul_assoc,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp,charge]
  linarith only [(Nat.cast_le (α:=ℝ)).mpr b,Nat.cast_nonneg (α:=ℝ) D]

theorem controlled.local_bound (a : controlled T D H) (g : G)
    (u : ‖w‖ ≤ exp |x|) : Estimate.bounded (view T g w) (charge x H D) := by
  intro i j
  rw [view,map_apply,read_as]
  exact local_size (H:=H) (fun k => by rw [coeff_map]; exact a.2.2 g _ _ k)
    (natDegree_map_le.trans (a.2.1 i j)) u

theorem controlled.close (a : controlled T D H) (g : G)
    (u : ‖w-x‖ ≤ exp (-K)) (k : 0 ≤ K) (b : charge x H D ≤ B) :
    Estimate.bounded (view T g w - view T g x) (B-K) := by
  intro i j
  rw [Matrix.sub_apply,view,view,map_apply,map_apply,read_as,read_as,sub_eq_add_neg B K,Real.exp_add]
  have e := variation (P:=(T i j).map (included g).toRingHom) (H:=H)
    (fun k => by rw [coeff_map]; exact a.2.2 g _ _ k)
    (natDegree_map_le.trans (a.2.1 i j)) (u.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr k)))
  exact e.trans (mul_le_mul (Real.exp_le_exp.mpr b) u (norm_nonneg _) (Real.exp_pos _).le)
end Kummer.OrbitDisk
end FeedbackProof
end
