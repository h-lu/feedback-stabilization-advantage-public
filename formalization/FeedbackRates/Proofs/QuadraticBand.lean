module

public import FeedbackRates.Proofs.QuadraticTransport

/-!
# One inequality for an entire band with explicit transport losses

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

variable {R : Type} [CommRing R]

namespace Shape
variable (q : Shape ι) [DecidableEq ι]

variable [Fintype ι]
variable (s : Size (Copies ι κ))

def error (D N : ℕ) := s.val (layer ι κ (D^2) N) - s.val (level ι κ N)

omit [DecidableEq ι] [Fintype ι] in
theorem error_nonneg (D N : ℕ) : 0 ≤ error s D N :=
  sub_nonneg.mpr (s.mono (level_le _ _))

theorem partition (n k D : ℕ) :
    s.val (level ι κ (n^k)) - s.val (level ι κ (n^(k+1))) ≤
      (∑ j, q.piece s n k (q.atSample D j)) + error s D (n^(k+1)) := by
  have h := s.cost_family (level ι κ (n^k))
    (fun j => q.test κ (q.atSample D j) (n^(k+1)))
  have e : level ι κ (n^k) ⊓ (⨅ j, q.test κ (q.atSample D j) (n^(k+1))) ≤
      layer ι κ (D^2) (n^(k+1)) := le_trans inf_le_right (q.joint _ _)
  unfold piece error
  rw [Size.cost] at h
  linarith only [h,s.mono e]

def source (n L : ℕ) := s.val ⊤ - s.val (level ι κ (n^L))

def target (n L : ℕ) := s.val ⊤ - s.val (q.test κ 0 (n^L))

theorem source_le (n L D : ℕ) :
    source s n L ≤ (∑ j, ∑ k ∈ Finset.range L, q.piece s n k (q.atSample D j)) +
      ∑ k ∈ Finset.range L, error s D (n^(k+1)) := by
  have r := Finset.sum_le_sum (s:=Finset.range L) (fun k _ => q.partition s n k D)
  have f : level ι κ (n^0) = ⊤ := by
    apply top_unique
    intro u _
    rw [level_mem]
    simp
  rw [Finset.sum_range_sub' (fun k => s.val (level ι κ (n^k))),f,
    Finset.sum_add_distrib,Finset.sum_comm] at r
  exact r

def discrepancy (n L D : ℕ) (z : Slot ι → Size (Copies ι κ)) :=
  ∑ j, ∑ k ∈ Finset.range L, (q.piece s n k (q.atSample D j) - q.piece (z j) n k 0)

theorem band (n L D : ℕ) (z : Slot ι → Size (Copies ι κ)) :
    source s n L ≤ (∑ j, q.target (z j) n L) + q.discrepancy s n L D z +
      ∑ k ∈ Finset.range L, error s D (n^(k+1)) := by
  refine (q.source_le s n L D).trans (add_le_add_left ?_ _)
  rw [discrepancy,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_sub_distrib]
  unfold target
  linarith only [q.pieces_le (z j) n L 0]

theorem upper (n L D : ℕ) (z : Slot ι → Size (Copies ι κ)) (B : ℝ)
    (u : ∀ j, q.target (z j) n L ≤ B) :
    source s n L ≤ (Fintype.card ι + 2 : ℝ)*B + q.discrepancy s n L D z +
      ∑ k ∈ Finset.range L, error s D (n^(k+1)) := by
  refine (q.band s n L D z).trans (add_le_add_left (add_le_add_left ?_ _) _)
  refine le_trans (Finset.sum_le_sum (fun j _ => u j)) ?_
  simp [Slot]
  linarith

end Shape

end Kummer
end FeedbackProof
end
