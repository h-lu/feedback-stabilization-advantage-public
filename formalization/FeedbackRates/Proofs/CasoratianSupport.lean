module

public import FeedbackRates.Proofs.CasoratianSampling

/-!
# A sufficient condition on the coordinate projections of the tested rows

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

/-- On every nonempty coordinate subset, some independent restrictions of the
tests have total order at least the given integer times the number of coordinates.
Untested columns of the completing basis have zero order. -/
def ample (V : Matrix κ ι ℂ) (o : κ → ℕ) (K : ℕ) :=
  ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] (i : τ ↪ ι),
    ∃ (W : Matrix τ τ ℂ) (e : τ → ℕ), W.det ≠ 0 ∧
      Fintype.card τ * K ≤ ∑ j, e j ∧
      ∀ j, e j ≠ 0 → ∃ u : κ, e j ≤ o u ∧ ∀ a, W a j = V u (i a)

abbrev live (P : ι → ℂ[X]) := {i // P i ≠ 0}

theorem on_support {v : ι → ℂ} (z : zerosAt p P v m J) [Fintype (live P)] :
    zerosAt (fun i : live P => p i) (fun i => P i) (fun i => v i) m J := by
  classical
  intro k h
  let s := Finset.univ.filter fun i => P i ≠ 0
  let f i := p i ^ m * v i * (taylor (m:ℂ) (P i)).coeff k
  have w : ∑ i ∈ s, f i = ∑ i, f i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ e => ?_
    have g : P i = 0 := by simpa [s] using e
    simp [f,g]
  rw [Finset.sum_subtype (p := fun i => P i ≠ 0) s (by simp [s])] at w
  exact w.trans (z _ h)

theorem complete (e : Function.Injective p) (a : ∀ i, p i ≠ 0)
    (b : ∀ i, (P i).natDegree < M * K)
    (v : ample V o K)
    (h : ∀ m < M + Fintype.card ι, ∀ u, zerosAt p P (V.row u) m (o u)) :
    P = 0 := by
  classical
  by_contra g
  obtain ⟨i,z⟩ := Function.ne_iff.mp g
  have : Nonempty (live P) := ⟨i,z⟩
  let l : live P ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨W,f,w,r,t⟩ := v l
  have k : ∀ m < M + Fintype.card (live P), ∀ j, zerosAt
      (fun i : live P => p i) (fun i => P i) (fun i => W i j) m (f j) := by
    intro m b' j k hk
    obtain ⟨u,u1,u2⟩ := t j (by omega)
    simp_rw [u2]
    exact on_support (h m (b'.trans_le
      (Nat.add_le_add_left (Fintype.card_subtype_le _) _)) u) k (hk.trans_le u1)
  have u := interval (e.comp l.injective) (fun i => a (l i)) (fun i => i.property) w k
  have y : degreeSum (fun i : live P => P i) < Fintype.card (live P) * (M*K) := by
    simpa only [degreeSum,Finset.sum_const,Finset.card_univ,smul_eq_mul] using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (f := fun i : live P => (P i).natDegree) (g := fun _ => M*K) (fun i _ => b i)
  rw [mul_left_comm] at y
  exact (Nat.mul_le_mul_left M r).not_gt (u.trans_lt y)

end LogMatrix.Casoratian
end FeedbackProof
end
