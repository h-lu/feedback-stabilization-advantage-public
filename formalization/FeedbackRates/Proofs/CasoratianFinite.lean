module

public import FeedbackRates.Proofs.CasoratianDenominator

/-!
# The finite rank estimate at an arbitrary sampling length

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}
variable {t : ι → ℝ} {E : ℕ}
variable {A D : ℕ} {S R : ℝ}
variable [Fintype κ] {T : ℕ} {δ : ℝ}

def precision (M N E J : ℕ) (B σ : ℝ) :=
  σ*((E:ℝ)-J) - (exp σ-1)*((M:ℝ)+N)*B - 2*B - 2*J

def price (M N L J : ℕ) (B S Y : ℝ) :=
  Y+(((M:ℝ)+N)*B+budget L J M N S)+1 + (((M:ℝ)+N)*B+7*L) +
    log (2*((N:ℝ)*L+1))

theorem price_nonneg (y : 0 ≤ Y) (b : 0 ≤ B) (s : 0 ≤ S) (M N L J : ℕ) :
    0 ≤ price M N L J B S Y := by
  have q : 0 ≤ log (2*((N:ℝ)*L+1)) :=
    Real.log_nonneg (by nlinarith [show 0 ≤ (N:ℝ)*L by positivity])
  unfold price budget
  positivity

theorem finite (j : 0 < J) (k : 0 < M*K) (e : J ≤ E) (c : A * J = M*K)
    (y : 0 ≤ Y) (b : 0 ≤ B) (s : 0 ≤ S) (r : 0 ≤ σ)
    (x : Function.Injective t) (l : ∀ i, |t i| ≤ B)
    (z : 0 < D) (u : (D:ℝ) ≤ exp B) (p : ∀ i, (D:ℂ)*powers t i ∈ integral)
    (v : ∀ a i, V a i ∈ integral) (w : ∀ a i, ‖V a i‖ ≤ exp Y)
    (h : ∀ a, o a ≤ J) (a : ample V o K)
    (q : 0 ≤ δ) (d : δ + (E+(M:ℝ)*K)*(moments t V o).rank ≤
      (Fintype.card ι:ℝ)*(M*K:ℝ)) :
    δ * precision M (Fintype.card ι) E J B σ ≤
      (Fintype.card ι:ℝ)*(M*K:ℝ) * price M (Fintype.card ι) (M*K) J B S Y := by
  let N := Fintype.card ι
  let L := M*K
  let W := grid (balanced J) (powers t) V o M L
  let U := low (balanced J) t V o M L J E
  let H := Y+(((M:ℝ)+N)*B+budget L J M N S)
  let G := ((M:ℝ)+N)*B+7*A*J
  have xn : Function.Injective (powers t) :=
    Complex.ofReal_injective.comp (Real.exp_injective.comp x)
  have wn : W.rank = N*L :=
    full xn (fun i => Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) k a (balanced_graded j)
  have un : U.rank ≤ (E+L)*(moments t V o).rank := compressed t V h (balanced_graded j) _ _ _
  rcases le_total (precision M N E J B σ) 0 with q'|q'
  · exact (mul_nonpos_of_nonneg_of_nonpos q q').trans
      (mul_nonneg (by positivity) (price_nonneg y b s _ _ _ _))
  have ap : Kummer.Estimate.bounded (W-U) (H-precision M N E J B σ) := by
    convert accuracy (M:=M) (F:=balanced J) (L:=L) l w (fun i m g => log_bound l m g i)
      r e h (fun l m al am => tile_cost s j al am) using 1
    unfold H N precision
    ring
  have g : 0 ≤ H+1+G := by unfold H G budget; positivity
  have f := rational_bound q' g (clearing_pos z M N A J).ne'
    (clearing_le u M N A J) (entries c.ge h p v) (grid_bound l w s j h M L) ap
  rw [wn] at f
  have low' : δ ≤ ((N*L:ℕ):ℝ)-U.rank := by
    apply le_sub_iff_add_le.mpr
    apply (add_le_add le_rfl (Nat.cast_le.mpr un)).trans
    simpa only [L,N,Nat.cast_mul,Nat.cast_add] using d
  refine (mul_le_mul_of_nonneg_right low' q').trans (f.trans_eq ?_)
  unfold Kummer.Estimate.expense H G N L price
  rw [mul_assoc (7:ℝ),← Nat.cast_mul,c]
  push_cast
  ring

end LogMatrix.Casoratian
end FeedbackProof
end
