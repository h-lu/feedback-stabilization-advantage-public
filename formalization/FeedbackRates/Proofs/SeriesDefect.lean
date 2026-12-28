module

public import FeedbackRates.Proofs.LevelBound

/-!
# Low-rank corrections to the finite central interval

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
variable [Fintype X] [DecidableEq X] {C B Y : ℝ}

theorem rank_change (F : Coordinates X) {a b : X → A} {s : Finset X}
    (h : ∀ x ∉ s, a x = b x) (g : G) :
    (conjugate (F.operator a) g - conjugate (F.operator b) g).rank ≤ s.card := by
  classical
  simp only [conjugate,Coordinates.operator,Matrix.map_mul,
    Matrix.diagonal_map (map_zero (included g)),← Matrix.sub_mul,← Matrix.mul_sub,
    Matrix.diagonal_sub]
  apply (Matrix.rank_mul_le_left _ _).trans
  apply (Matrix.rank_mul_le_right _ _).trans
  rw [Matrix.rank_diagonal,Fintype.card_subtype]
  apply Finset.card_le_card
  intro x k
  by_contra v
  exact (Finset.mem_filter.mp k).2 (sub_eq_zero.mpr (congrArg _ (h x v)))

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def compressed (F : Coordinates (ι → κ)) (d : κ → Fin n) (D : ℕ) (r : A) :=
  F.operator (fun x => band n (recenter n (Fintype.card ι)) D r (series d x))

def ordinary (F : Coordinates (ι → κ)) (d : κ → Fin n) (r : A) :=
  F.operator (fun x => r^(series d x) * (r^n)^(recenter n (Fintype.card ι)))

theorem series_rank (F : Coordinates (ι → κ)) (d : κ → Fin n) (D : ℕ)
    {r : A} (v : r ≠ 0) (g : G) :
    (conjugate (compressed F d D r) g - conjugate (ordinary F d r) g).rank ≤
      (outside d D ι).card := by
  apply rank_change
  intro x k
  apply band_exact v
  exact Nat.le_of_not_lt fun l => k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)

theorem rank_bound (F : Coordinates (ι → κ)) {d : κ → Fin n} (D : ℕ)
    {r : A} (v : r ≠ 0) (p : 0 < n) (e : κ ≃ κ)
    (u : ∀ j, d (e j) = (d j).rev) (g : G) :
    (conjugate (compressed F d D r) g - conjugate (ordinary F d r) g).rank * (D:ℝ)^2 ≤
      Fintype.card (ι → κ) * (2*(Fintype.card ι:ℝ)+2) :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (series_rank F d D v g))
    (sq_nonneg _)).trans (outside_bound p e u D)

theorem compressed_cost {F : Coordinates (ι → κ)} {d : κ → Fin n} {q : ℚ} {r : A}
    (eq : r^n = q) (cc : Control q C)
    (orth : orthogonal F) (a : IsPrimitiveRoot z n) (p : 0 < n)
    (e : κ ≃ κ) (u : ∀ j, d (e j) = (d j).rev)
    (h : ∀ i, knows F.frame z (fun x => (d (x i)).val)) (D : ℕ)
    (f : 0 ≤ Y) (s : 2*(Fintype.card ι:ℝ)+2 ≤ Y^2)
    (h₀ : (multiplier n q D:ℝ) ≤ exp B) (h₂ : log 2+C+D*(5+3*C)+Y ≤ B) :
    affordable (present (compressed F d D r)) B :=
  total_cost eq cc orth a p (fun i x => (d (x i)).val) h
    (fun _ _ => Fin.isLt _) Finset.univ _ D h₀ (mean_abs p e u f s) h₂

end Window

end Kummer
end FeedbackProof
end
