module

public import FeedbackRates.Proofs.VolumeLoss

/-!
# Rank-sensitive control of an additive change in the columns

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

open Matrix
variable [Fintype ι] [Fintype κ]
  {M X E : Matrix ι κ ℂ} {Z : Matrix ι κ A}

variable [DecidableEq ι]

variable [DecidableEq κ] {τ : Type} [Fintype τ]

def appendCols (P : Matrix κ τ ℂ) : Matrix κ (κ ⊕ τ) ℂ :=
  Matrix.of fun i => Sum.elim ((1 : Matrix κ κ ℂ) i) (P i)

def appendRows (Q : Matrix τ κ ℂ) : Matrix (κ ⊕ τ) κ ℂ :=
  Matrix.of (Sum.elim (1 : Matrix κ κ ℂ) Q)

theorem compose_both (P : Matrix κ τ ℂ) (Q : Matrix τ κ ℂ) :
    appendCols P * appendRows Q = 1 + P * Q := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply,Matrix.mul_apply]
  change ((1:Matrix κ κ ℂ) * 1 : Matrix κ κ ℂ) i j + (P*Q) i j = _
  rw [Matrix.mul_one]
  rfl

theorem unit_energy (i : κ) : energy ((1:Matrix κ κ ℂ).row i) = 1 := by
  simp [energy,Matrix.one_apply,apply_ite]

theorem row_bound {P : Matrix κ τ ℂ} (h : ∀ i, energy (P.row i) ≤ 1) :
    ∀ i, energy ((appendCols P).row i) ≤ exp (2*1) := by
  intro i
  rw [energy,Fintype.sum_sum_type]
  change energy ((1:Matrix κ κ ℂ).row i) + energy (P.row i) ≤ _
  rw [unit_energy]
  linarith [h i,Real.add_one_le_exp (2*1)]

theorem small.add_factor {P : Matrix κ τ ℂ} {Q : Matrix τ κ ℂ}
    (h : small M B) (a : ∀ i, energy (P.row i) ≤ 1)
    {w : τ → ℝ} (p : ∀ i, 0 ≤ w i)
    (q : ∀ i, energy (Q.row i) ≤ exp (2 * w i)) :
    small (M + M*P*Q) (B + 3*Fintype.card κ + Fintype.card τ + ∑ i, w i) := by
  let f := Sum.elim (fun _ : κ => (0:ℝ)) w
  have t : ∀ i, 0 ≤ f i := by
    intro i
    cases i
    · exact le_rfl
    exact p _
  have l : ∀ i, energy ((appendRows Q).row i) ≤ exp (2 * f i) := by
    intro i
    cases i with
    | inr i => exact q _
    | inl i =>
      change energy ((1:Matrix κ κ ℂ).row i) ≤ exp (2*0)
      rw [unit_energy,mul_zero,Real.exp_zero]
  have e := (h.extend (f:=fun _ => 1) (fun _ => zero_le_one) (row_bound a)).extend t l
  rw [Matrix.mul_assoc,compose_both,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,
    Fintype.sum_sum_type f,Fintype.card_sum,Nat.cast_add] at e
  simp only [f,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,
    zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at e
  convert e using 1
  ring

theorem add_log_bound {P : Matrix κ τ ℂ} {Q : Matrix τ κ ℂ}
    (v : 0 < content M) (b : 0 < content X) (e : X = M + M*P*Q)
    (a : ∀ i, energy (P.row i) ≤ 1)
    {w : τ → ℝ} (p : ∀ i, 0 ≤ w i)
    (q : ∀ i, energy (Q.row i) ≤ exp (2 * w i)) :
    logVolume X - logVolume M ≤ 4*Fintype.card κ + Fintype.card τ + ∑ i, w i := by
  subst X
  have k := ((small.volume v).add_factor a p q).upper_volume b
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card κ)]

end Estimate

end Kummer
end FeedbackProof
end
