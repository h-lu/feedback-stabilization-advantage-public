module

public import FeedbackRates.Proofs.EnergyDefect

/-!
# Rank transfer with a dimension-independent energy cost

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

def rows (M : Matrix ι κ ℂ) (B : ℝ) :=
  ∀ i, energy (M.row i) ≤ exp (2*B)

def close (M : Matrix ι κ ℂ) (B K : ℝ) (k : ℕ) :=
  ∃ P E : Matrix ι κ ℂ, M = P + E ∧ P.rank ≤ k ∧ rows P B ∧ rows E (B-K)

omit [Fintype ι] in
theorem rows.mono (a : rows M B) (h : B ≤ C) : rows M C := fun i =>
  (a i).trans (Real.exp_le_exp.mpr (by linarith))

omit [Fintype ι] in
theorem rows.restrict {J T : Type} [Fintype T] (a : rows M B) (r : J → ι) (c : T ↪ κ) :
    rows (M.submatrix r c) B :=
  fun i => (energy_restriction M r c i).trans (a _)

omit [Fintype ι] in
theorem close.mono (a : close M B K k) (h : B ≤ C) (l : Y ≤ K) :
    close M C Y k := by
  obtain ⟨P,E,e,u,v,s⟩ := a
  exact ⟨P,E,e,u,v.mono h,s.mono (sub_le_sub h l)⟩

omit [Fintype ι] in
theorem close.minor {J T : Type} [Fintype T] (a : close M B K k) (r : J → ι) (c : T ↪ κ) :
    close (M.submatrix r c) B K k := by
  obtain ⟨P,E,e,u,v,s⟩ := a
  exact ⟨P.submatrix r c,E.submatrix r c,by rw [e]; rfl,
    (P.rank_submatrix_le r c).trans u,v.restrict r c,s.restrict r c⟩

theorem witness (Z : Matrix ι κ A) :
    ∃ r : Fin Z.rank → ι, ∃ c : Fin Z.rank ↪ κ, (Z.submatrix r c).det ≠ 0 := by
  obtain ⟨r,c,e⟩ := full_minor Z
  refine ⟨r,⟨c,?_⟩,e⟩
  intro i j h
  exact (linearIndependent_cols_of_det_ne_zero e).injective
    (show (Z.submatrix r c).col i = _ from funext fun u => by
      change Z (r u) (c i) = Z (r u) (c j)
      rw [h])

omit [Fintype ι] in
theorem scaled (a : rows M B) {v : ℂ} (b : ‖v‖ ≤ exp C) : rows (v • M) (B+C) := by
  intro i
  change energy (fun j => v * M.row i j) ≤ _
  rw [energy_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) b 2) (a i)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans ?_
  rw [sq,← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem close.scale (a : close M B K k) {v : ℂ} (b : ‖v‖ ≤ exp C) :
    close (v • M) (B+C) K k := by
  obtain ⟨P,E,e,u,t,s⟩ := a
  refine ⟨v • P,v • E,by rw [e,smul_add],(scale_le _ _).trans u,scaled t b,?_⟩
  rw [add_sub_right_comm]
  exact scaled s b

end Band

end Kummer
end FeedbackProof
end
