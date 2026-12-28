module

public import FeedbackRates.Proofs.SeriesScale

/-!
# Scale-free form of comparison for a finite family of roots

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

namespace Window
variable {X : Type}

open Matrix Estimate
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {F : Coordinates (ι → κ)} {τ : Type} [Fintype τ] {C K Y B R : ℝ}
  {H L : Subgroup G} [H.FiniteIndex] [L.FiniteIndex]

theorem margin_mul (H : Subgroup G) (d : ℕ) (h : margin H d B < R) (y : 0 < Y) :
    margin H d (B*Y) < R*Y := by
  unfold margin at *
  simpa only [mul_assoc] using mul_lt_mul_of_pos_right h y

def loss (B C K R : ℝ) (m : ℕ) :=
  R + 20 + 2*((1/(m:ℝ)^2) * (2*K + m*B) + (1+C))

theorem loss_upper (v : 1 ≤ Y) :
    R*Y+1+2*allowance C (K*Y) Y (m*B*Y) (1/(m:ℝ)^2) ≤ Y * loss B C K R m := by
  unfold loss allowance
  linarith only [v]

theorem stable_series (a : G ⧸ H) (b : G ⧸ L) (orth : orthogonal F)
    {q : τ → ℚ} {r : τ → A} (eq : ∀ j, (r j)^n = q j) (v : ∀ j, r j ≠ 0)
    (cc : ∀ j, Control (q j) C) (u : IsPrimitiveRoot z n) (p : 0 < n)
    {d : τ → κ → Fin n} (e : τ → κ ≃ κ) (l : ∀ j i, d j (e j i) = (d j i).rev)
    (h : ∀ j i, knows F.frame z (fun x => (d j (x i)).val))
    (w : τ → ((ι → κ) ⊕ (ι → κ)) → ℝ) (k₀ : 0 ≤ K)
    (k : ∀ j i, |w j i| ≤ K*width (Fintype.card ι)) (pm : 0 < m)
    (b₀ : ∀ i, budget n (q i) C ≤ B)
    (uH : margin H (Fintype.card τ) (m*B) < R)
    (uL : margin L (Fintype.card τ) (m*B) < R) :
    ∃ g g' : G, (g : G ⧸ H) = a ∧ (g' : G ⧸ L) = b ∧ ∀ i,
    |observation (present (ordinary F (d i) (r i))) (w i) g -
      observation (present (ordinary F (d i) (r i))) (w i) g'| <
      Fintype.card (ι → κ) * (width (Fintype.card ι) * loss B C K R m) := by
  cases isEmpty_or_nonempty τ with
  | inl em =>
    exact ⟨a.out,b.out,QuotientGroup.out_eq' _,QuotientGroup.out_eq' _,isEmptyElim⟩
  | inr ne =>
    let Y := width (Fintype.card ι)
    let D := m*Y
    have t : 1 ≤ (Y:ℝ) := width_one _
    have y : 0 < (Y:ℝ) := by linarith
    obtain ⟨pD,hD⟩ := works (d:=Fintype.card ι) m pm
    have by' (i : τ) : (D:ℝ) * budget n (q i) C ≤ m*B*Y := by
      apply (mul_le_mul_of_nonneg_left (b₀ i) (Nat.cast_nonneg D)).trans_eq
      rw [show D = m*Y from rfl,Nat.cast_mul]
      ring
    have e₀ (j : τ) : (multiplier n (q j) D:ℝ) ≤ exp (m*B*Y) :=
      (budget_clears p _ (cc j).pos pD).trans (Real.exp_le_exp.mpr (by' _))
    obtain ⟨j⟩ := ne
    have low : (Y:ℝ) ≤ (D:ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left Y pm)
    have b₂ := (budget_large n (q j) (cc j).pos pD low).trans (by' j)
    obtain ⟨g,g',j,j',t'⟩ := compare_series (B:=m*B*Y) (F:=F) (d:=d)
      a b orth eq v cc u p e l h w (by positivity) k y.le (width_bound _) pD hD e₀ b₂
      (margin_mul _ _ uH y) (margin_mul _ _ uL y)
    exact ⟨g,g',j,j',fun i => (t' i).trans_le (mul_le_mul_of_nonneg_left
      (loss_upper t) (Nat.cast_nonneg _))⟩

end Window

end Kummer
end FeedbackProof
end
