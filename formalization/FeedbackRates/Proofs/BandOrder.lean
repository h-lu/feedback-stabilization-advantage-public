module

public import FeedbackRates.Proofs.QuadraticLine

/-!
# Finite subband inequalities for supermodular sizes on lattices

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

/-- Size remaining after restriction to a subgroup. No normalization is required. -/
structure Size (V : Type) [AddCommGroup V] where
  val : AddSubgroup V → ℝ
  mono : Monotone val
  supermodular : ∀ A B, val A + val B ≤ val (A ⊓ B) + val (A ⊔ B)

namespace Size

variable {V : Type} [AddCommGroup V] (s : Size V)
  {U U' W W' : AddSubgroup V}

def cost (A B : AddSubgroup V) := s.val A - s.val (A ⊓ B)

theorem cost_nonneg (A B : AddSubgroup V) : 0 ≤ s.cost A B :=
  sub_nonneg.mpr (s.mono inf_le_left)

theorem cost_mono (u : U ≤ U') (W : AddSubgroup V) : s.cost U W ≤ s.cost U' W := by
  have f := s.supermodular U (U' ⊓ W)
  rw [← inf_assoc,inf_eq_left.mpr u] at f
  have h : U ⊔ U' ⊓ W ≤ U' := sup_le u inf_le_left
  unfold cost
  linarith only [f,s.mono h]

theorem cost_inf (U W W' : AddSubgroup V) :
    s.cost U (W ⊓ W') ≤ s.cost U W + s.cost U W' := by
  have t := s.cost_mono (show U ⊓ W ≤ U from inf_le_left) W'
  unfold cost at *
  rw [← inf_assoc]
  linarith only [t]

theorem cost_finset (U : AddSubgroup V) (f : κ → AddSubgroup V) (E : Finset κ) :
    s.cost U (E.inf f) ≤ ∑ i ∈ E, s.cost U (f i) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [cost]
  | @insert i E hi ih =>
    rw [Finset.inf_insert,Finset.sum_insert hi]
    exact (s.cost_inf U _ _).trans (add_le_add le_rfl ih)

theorem cost_family [Fintype κ] (U : AddSubgroup V) (f : κ → AddSubgroup V) :
    s.cost U (⨅ i, f i) ≤ ∑ i, s.cost U (f i) := by
  simpa only [Finset.inf_eq_iInf,Finset.mem_univ,iInf_pos] using s.cost_finset U f Finset.univ

theorem cost_step (u : U ≤ W) (w : W' ≤ W) :
    s.cost U W' ≤ s.val W - s.val W' := by
  have t := s.cost_mono u W'
  simpa only [cost,inf_eq_right.mpr w] using t

def total (A : ℕ → AddSubgroup V) (L : ℕ) := s.val (A 0) - s.val (A L)

theorem cost_sum (U W : ℕ → AddSubgroup V) (u : ∀ k, U k ≤ W k)
    (w : ∀ k, W (k+1) ≤ W k) (L : ℕ) :
    ∑ k ∈ Finset.range L, s.cost (U k) (W (k+1)) ≤ s.total W L := by
  refine le_trans (Finset.sum_le_sum (fun i _ => s.cost_step (u i) (w i))) ?_
  rw [Finset.sum_range_sub']
  exact le_rfl

end Size

end Kummer
end FeedbackProof
end
