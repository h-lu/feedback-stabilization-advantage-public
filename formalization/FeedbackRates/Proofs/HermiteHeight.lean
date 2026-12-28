module

public import FeedbackRates.Proofs.HermiteLoss

/-!
# Uniform coefficient control for products of polynomial blocks

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}

theorem weaken (p : Cluster.short P i H) (d : i ≤ j) (v : H ≤ B) : Cluster.short P j B :=
  ⟨fun k l => (p.1 k l).trans d,fun a b k => (p.2 a b k).trans (Real.exp_le_exp.mpr v)⟩

theorem fixed_block (P : Block r) : ∃ H : ℝ, 0 ≤ H ∧ Cluster.short P
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (P i j).natDegree) H := by
  let s (i j : Fiber r) := (P i j).supNorm
  let H := ∑ i, ∑ j, s i j
  have y (i j) : 0 ≤ s i j := Polynomial.supNorm_nonneg _
  have w (i) : 0 ≤ ∑ j, s i j := Finset.sum_nonneg fun j _ => y i j
  refine ⟨H,Finset.sum_nonneg fun i _ => w i,fun i j => ?_,fun i j k => ?_⟩
  · exact (Finset.le_sup (f:=fun j => (P i j).natDegree) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i => Finset.univ.sup fun j => (P i j).natDegree)
        (Finset.mem_univ i))
  have q : s i j ≤ H := (Finset.single_le_sum (f:=fun j => s i j) (fun j _ => y i j)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i => ∑ j, s i j)
      (fun i _ => w i) (Finset.mem_univ i))
  have m := (Polynomial.le_supNorm (P i j) k).trans q
  rw [Int.norm_eq_abs] at m
  exact m.trans (by linarith only [Real.add_one_le_exp H])

theorem short_times (p : Cluster.short P i H) {v : ℤ} (s : |(v:ℝ)| ≤ exp B) :
    Cluster.short (C v • P) i (B+H) := by
  constructor
  · exact fun a b => (natDegree_C_mul_le v _).trans (p.1 a b)
  intro a b k
  rw [Matrix.smul_apply,smul_eq_mul,coeff_C_mul,Int.cast_mul,abs_mul,Real.exp_add]
  exact mul_le_mul s (p.2 a b k) (abs_nonneg _) (Real.exp_pos _).le

theorem short_sum (p : Cluster.short P i H) (q : Cluster.short Q i B) :
    Cluster.short (P+Q) i (max H B + 1) := by
  refine ⟨fun a b => (natDegree_add_le _ _).trans (max_le (p.1 a b) (q.1 a b)),?_⟩
  intro a b k
  rw [Matrix.add_apply,coeff_add,Int.cast_add,Real.exp_add]
  apply (abs_add_le _ _).trans
  have a' := (p.2 a b k).trans (Real.exp_le_exp.mpr (le_max_left H B))
  have b' := (q.2 a b k).trans (Real.exp_le_exp.mpr (le_max_right H B))
  linarith only [a',b',mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
    (Real.exp_pos (max H B)).le]

theorem short_prod (p : Cluster.short P i H) (q : Cluster.short Q j B) :
    Cluster.short (P*Q) (i+j) ((r:ℝ)+((i+j:ℕ):ℝ)+(H+B)) := by
  refine ⟨fun a b => ?_,?_⟩
  · rw [Matrix.mul_apply]
    exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
      natDegree_mul_le.trans (Nat.add_le_add (p.1 _ _) (q.1 _ _))
  intro a b k
  rw [Matrix.mul_apply,finsetSum_coeff,Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ (exp ((i+j:ℕ)+ (H+B))) (fun t _ => ?_)).trans
  · rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
      add_assoc,Real.exp_add (r:ℝ)]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
  by_cases h : (P a t * Q t b).natDegree < k
  · rw [coeff_eq_zero_of_natDegree_lt h,Int.cast_zero,abs_zero]
    exact (Real.exp_pos _).le
  have v := (le_of_not_gt h).trans (natDegree_mul_le.trans
    (Nat.add_le_add (p.1 a t) (q.1 t b)))
  rw [coeff_mul,Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ (exp (H+B)) (fun l _ => ?_)).trans
  · rw [nsmul_eq_mul,Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one,Real.exp_add ((i+j:ℕ):ℝ)]
    exact mul_le_mul_of_nonneg_right ((Real.add_one_le_exp _).trans
      (Real.exp_le_exp.mpr (Nat.cast_le.mpr v))) (Real.exp_pos _).le
  rw [Int.cast_mul,abs_mul,Real.exp_add]
  exact mul_le_mul (p.2 _ _ _) (q.2 _ _ _) (abs_nonneg _) (Real.exp_pos _).le
end Hermite
end LogMatrix
end FeedbackProof
end
