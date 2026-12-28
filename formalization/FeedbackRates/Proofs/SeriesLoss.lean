module

public import FeedbackRates.Proofs.SeriesGrowth

/-!
# Uniform control of all capped observation weights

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
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : Coordinates (ι → κ)} {d : κ → Fin n} {q : ℚ} {r : A} {C K Y B : ℝ}

def allowance (C K Y B δ : ℝ) := 9 + (δ * (2*K+B) + (1+C)*Y)

theorem weighted_loss (eq : r^n = q) (cc : Control q C)
    (orth : orthogonal F) (p : 0 < n) (v : r ≠ 0) (e : κ ≃ κ)
    (u : ∀ j, d (e j) = (d j).rev)
    (g : G) {w : (ι → κ) ⊕ (ι → κ) → ℝ} (k₀ : 0 ≤ K) (k : ∀ i, |w i| ≤ K)
    (f : 0 ≤ Y) (l : 2*(Fintype.card ι:ℝ)+2 ≤ Y^2)
    (pD : 0 < D) {δ : ℝ} (h : Y^2 ≤ δ*D^2)
    (b : log 2+C+D*(5+3*C)+Y ≤ B) :
    |observation (present (compressed F d D r)) w g -
      observation (present (ordinary F d r)) w g| ≤
      Fintype.card (ι → κ) * allowance C K Y B δ := by
  let s := outside d D ι
  have out : (s.card:ℝ) ≤ Fintype.card (ι → κ) * δ := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (D:ℝ)^2)
    rw [mul_assoc]
    exact (outside_bound p e u D).trans (mul_le_mul_of_nonneg_left
      (l.trans h) (Nat.cast_nonneg _))
  unfold compressed ordinary
  apply (tail_support orth g k k₀ (s:=s) ?_
    (f:=fun x => growthRate C D (depth d x)) (fun _ => growth_nonneg cc.pos _ _)
    (fun x => (both_bounds eq cc g p v _ _ _).1)
    (fun x => (both_bounds eq cc g p v _ _ _).2)).trans
  · apply (add_le_add le_rfl (sum_growth _ cc.pos
      (mean_abs (ι:=ι) p e u f l) s)).trans
    have c := cc.pos
    have t : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
    have m := mul_le_mul out (show 2*K + log 2 + C + D*(5+3*C) ≤ 2*K+B by linarith)
      (by positivity) ((Nat.cast_nonneg _).trans out)
    unfold allowance
    linarith only [m]
  intro x hx
  exact band_exact v (Nat.le_of_not_lt fun j => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j⟩))

end Window

end Kummer
end FeedbackProof
end
