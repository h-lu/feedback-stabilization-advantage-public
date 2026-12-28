module

public import FeedbackRates.Proofs.PatchExistence
public import FeedbackRates.Proofs.PolynomialMeasure

/-!
# Detecting exact polynomial identities by a single small value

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

variable {w : ι → Cell} {t : Fin 4 → ℝ}

open Polynomial
variable {p : ι → ℤ[X]} {α M σ D : ℝ} {j : ℕ}

def action (p : ι → ℤ[X]) (a : ι → ℤ) : ℤ[X] :=
  ∑ i, C (a i) * p i

variable {a : ι → ℤ}

theorem action.degree (a : ι → ℤ) (d : ∀ i, (p i).natDegree ≤ j) :
    (action p a).natDegree ≤ j :=
  natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans (d i))

theorem action.read (a : ι → ℤ) (p : ι → ℤ[X]) (x : ℝ) :
    aeval x (action p a) = ∑ i, (a i:ℝ) * aeval x (p i) := by
  simp [action]

theorem action.control (b : ∀ i, bounded (p i) (exp U)) (l : ∀ i, |(a i:ℝ)| ≤ exp B)
    (num : (Fintype.card ι:ℝ) ≤ exp H) : bounded (action p a) (exp (H+B+U)) := by
  intro k
  simp only [action,finsetSum_coeff,coeff_C_mul,Int.cast_sum,Int.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have r := Finset.sum_le_card_nsmul Finset.univ
    (fun i => |(a i:ℝ) * ((p i).coeff k:ℝ)|) (exp B*exp U) fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (l i) (b i k) (abs_nonneg _) (Real.exp_pos _).le
  rw [nsmul_eq_mul,Finset.card_univ] at r
  rw [add_assoc,Real.exp_add,Real.exp_add]
  exact r.trans (mul_le_mul_of_nonneg_right num (by positivity))

def gap (α : ℝ) (j : ℕ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ p : ℤ[X], p ≠ 0 → p.natDegree ≤ j →
    ∀ {H : ℝ}, bounded p H → exp (-(M*(1+log H))) ≤ |aeval α p|

theorem gap.exists_of_measure (v : poly_measure α) (j : ℕ) : ∃ M, gap α j M := v j

theorem gap.force (h : gap α j M) {P : ℤ[X]} (d : P.natDegree ≤ j) (q : bounded P (exp H))
    (r : |aeval α P| ≤ exp B) (y : B < -(M*(1+H))) : P = 0 := by
  by_contra n
  have a := (h.2 P n d q).trans r
  rw [Real.log_exp,Real.exp_le_exp] at a
  exact y.not_ge a

end LogMatrix.Patch
end FeedbackProof
end
