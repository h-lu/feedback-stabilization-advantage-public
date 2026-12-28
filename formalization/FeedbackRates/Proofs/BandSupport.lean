module

public import FeedbackRates.Proofs.BandBounds

/-!
# Exceptional coordinates cost at most their number in rank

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

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] [Fintype κ] {Z : Matrix ι κ A} {M P E : Matrix ι κ ℂ}

variable [Fintype X] [DecidableEq X] {f : X → A} {u v : X → ℂ} {g : G}

variable {S : Type} [Field S] {a b : X → S} {s : Finset X}

theorem subadditive (M N : Matrix ι κ S) :
    (M+N).rank ≤ M.rank + N.rank := by
  obtain ⟨a,b,h⟩ := factors M
  obtain ⟨c,d,g⟩ := factors N
  refine le_trans (sum_rank (τ:=Fin M.rank ⊕ Fin N.rank)
    (fun i => Sum.elim (a i) (c i)) (Sum.elim b d) ?_) (by simp)
  intro i j
  rw [Matrix.add_apply,h,g,Fintype.sum_sum_type]
  rfl

theorem coordinate_loss (M : Matrix ι κ S) (L : Matrix ι X S) (R : Matrix X κ S)
    (e : ∀ i ∉ s, a i = b i) :
    (M+L*diagonal a*R).rank ≤ (M+L*diagonal b*R).rank + s.card := by
  classical
  let D := diagonal a - diagonal b
  have h : D.rank ≤ s.card := by
    rw [show D = _ from Matrix.diagonal_sub a b,Matrix.rank_diagonal,Fintype.card_subtype]
    refine Finset.card_le_card fun i p => ?_
    by_contra v
    exact (Finset.mem_filter.mp p).2 (sub_eq_zero.mpr (e i v))
  have l : (L*D*R).rank ≤ s.card :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h)
  have u := (subadditive (M+L*diagonal b*R) (L*D*R)).trans (Nat.add_le_add_left l _)
  rwa [show D = diagonal a - diagonal b from rfl,Matrix.mul_sub,Matrix.sub_mul,
    add_assoc,add_sub_cancel] at u

def cut (s : Finset X) (a : X → S) : X → S :=
  fun i => if i ∈ s then 0 else a i

omit [Fintype X] in
theorem cut_value (s : Finset X) (a : X → S) (i : X) (p : i ∉ s) : cut s a i = a i :=
  ite_eq_right p

namespace Probe

theorem loss (P : Probe X ι κ) (s : Finset X) (f : X → A) :
    (P.apply f).rank ≤ (P.apply (cut s f)).rank + s.card :=
  coordinate_loss P.base P.left P.right fun i p => (cut_value s f i p).symm

theorem loss_at (P : Probe X ι κ) (g : G) (s : Finset X) (u : X → ℂ) :
    (P.view g (cut s u)).rank ≤ (P.view g u).rank + s.card :=
  coordinate_loss _ _ _ fun i p => cut_value s u i p

end Probe

end Band

end Kummer
end FeedbackProof
end
