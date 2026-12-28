module

public import FeedbackRates.Proofs.PatchHeight

/-!
# Small integral solutions of a finite family of exact equations

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

theorem below_one {x : ℝ} (z : Zval x) (a : |x| < 1) : x = 0 := by
  by_contra v
  have h := integral_lower v zero_lt_one (by simpa using z)
  linarith

theorem pigeon_exact {τ : Type} [Fintype τ] {L : ℕ} (h : 1 ≤ H)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (l : 1 ≤ (L:ℝ))
    (cards : 24*Fintype.card τ*L < Fintype.card ι)
    (A : τ → ι → ℝ) (a : ∀ j i, Zval (A j i)) (b : ∀ j i, |A j i| ≤ exp (L*H)) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ (∀ i, Zval (c i)) ∧ (∀ i, |c i| ≤ exp H) ∧
      ∀ j, ∑ i, c i * A j i = 0 := by
  let e := Fintype.equivFin τ
  have g : 0 < (L:ℝ)*H := by exact mul_pos (by linarith) (by linarith)
  obtain ⟨c,n,z,y,p⟩ := pigeon h num l cards
    (fun j i => A (e.symm j) i / exp (L*H)) (fun j i => by
      rw [abs_div,Real.abs_exp]
      exact (div_le_one (Real.exp_pos _)).mpr (b _ _))
  refine ⟨c,n,z,y,fun j => below_one (Zval.sum fun i => (z i).mul (a j i)) ?_⟩
  have m := p (e j)
  simp only [Equiv.symm_apply_apply,mul_div_assoc',← Finset.sum_div,abs_div,Real.abs_exp] at m
  refine ((div_le_iff₀ (Real.exp_pos _)).mp m).trans_lt ?_
  rw [← Real.exp_add,Real.exp_lt_one_iff]
  linarith

theorem sample_size {a : Cell} (h : box T a) (x y : Fin K) :
    |linear a x.val y.val| ≤ T*(1+(K:ℝ))^2 := by
  have b (i) : (a i:ℝ) ≤ T := by exact_mod_cast h i
  have c (v : Fin K) : (v.val:ℝ) ≤ K := by exact_mod_cast v.isLt.le
  have d (i j) : (a i:ℝ) + a j * x.val ≤ T + T*(K:ℝ) :=
    add_le_add (b i) (mul_le_mul (b j) (c x) (by positivity) (by positivity))
  rw [linear,abs_of_nonneg (by positivity)]
  apply (add_le_add (d 0 1) (mul_le_mul (d 2 3) (c y) (by positivity) (by positivity))).trans
  exact le_of_eq (by ring)

end LogMatrix.Patch
end FeedbackProof
end
