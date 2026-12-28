module

public import FeedbackRates.Proofs.SeriesLoss

/-!
# Simultaneous comparison for true powers with centered exponents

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
  {F : Coordinates (ι → κ)} {τ : Type} [Fintype τ] {C K Y B δ R : ℝ}
  {H L : Subgroup G} [H.FiniteIndex] [L.FiniteIndex]

theorem compare_series (a : G ⧸ H) (b : G ⧸ L) (orth : orthogonal F)
    {q : τ → ℚ} {r : τ → A} (eq : ∀ j, (r j)^n = q j) (v : ∀ j, r j ≠ 0)
    (cc : ∀ j, Control (q j) C) (u : IsPrimitiveRoot z n) (p : 0 < n)
    {d : τ → κ → Fin n} (e : τ → κ ≃ κ) (l : ∀ j i, d j (e j i) = (d j i).rev)
    (h : ∀ j i, knows F.frame z (fun x => (d j (x i)).val))
    (w : τ → ((ι → κ) ⊕ (ι → κ)) → ℝ) (k₀ : 0 ≤ K) (k : ∀ j i, |w j i| ≤ K)
    (f : 0 ≤ Y) (s : 2*(Fintype.card ι:ℝ)+2 ≤ Y^2)
    (pD : 0 < D) (hD : Y^2 ≤ δ*D^2)
    (b₀ : ∀ i, (multiplier n (q i) D:ℝ) ≤ exp B) (b₂ : log 2+C+D*(5+3*C)+Y ≤ B)
    (uH : margin H (Fintype.card τ) B < R) (uL : margin L (Fintype.card τ) B < R) :
    ∃ g g' : G, (g : G ⧸ H) = a ∧ (g' : G ⧸ L) = b ∧ ∀ i,
    |observation (present (ordinary F (d i) (r i))) (w i) g -
      observation (present (ordinary F (d i) (r i))) (w i) g'| <
      Fintype.card (ι → κ) * (R+1+2*allowance C K Y B δ) := by
  let T := fun i => present (compressed F (d i) D (r i))
  have cost : ∀ i, affordable (T i) B := fun i =>
    compressed_cost (F:=F) (d:=d i) (Y:=Y) (eq i) (cc i) orth u p (e i) (l i) (h i)
      D f s (b₀ i) b₂
  obtain ⟨g,g',j,j',e'⟩ := compare_grams (T:=T)
    (I:=fun _ => ι → κ) (J:=fun _ => (ι → κ) ⊕ (ι → κ)) a b cost w uH uL
  refine ⟨g,g',j,j',fun i => ?_⟩
  have t (x : G) := weighted_loss (d:=d i) (Y:=Y) (D:=D) (eq i) (cc i) orth p (v i)
    (e i) (l i) x k₀ (k i) f s pD hD b₂
  have e₁ := e' i
  dsimp only [T] at e₁
  rw [Fintype.card_sum,Nat.cast_add] at e₁
  apply abs_lt.mpr
  constructor <;> linarith only [abs_le.mp (t g),abs_le.mp (t g'),abs_lt.mp e₁]

end Window

end Kummer
end FeedbackProof
end
