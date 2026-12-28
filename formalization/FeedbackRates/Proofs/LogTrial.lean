module

public import FeedbackRates.Proofs.LogBasis

/-!
# Testing the two simultaneous orderings after an exact rational change of basis

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

theorem diag_mul (P Q : Mat d) (C D : Mat k) :
    Direct.diag P C * Direct.diag Q D = Direct.diag (P*Q) (C*D) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  obtain ⟨x,y,rfl⟩ := Block.split_vec z
  rw [← Matrix.mulVec_mulVec,Direct.act,Direct.act,Direct.act,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

theorem diag_one : Direct.diag (1 : Mat d) (1 : Mat k) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  obtain ⟨x,y,rfl⟩ := Block.split_vec z
  rw [Direct.act,Matrix.one_mulVec,Matrix.one_mulVec,Matrix.one_mulVec]

theorem move (A : Family 2 2) (r : Fin 2 → Vec k) :
    F (extend A r) = F (extend (tri A) r) ∧ L (extend A r) = L (extend (tri A) r) := by
  apply similar (P := Direct.diag (U A) (1:Mat k))
  · exact inverse_det (Q := Direct.diag (V A) 1) (by rw [diag_mul,vu,Matrix.one_mul,diag_one])
  intro i
  change Direct.diag _ _ * Direct.diag (A i) (Matrix.diagonal (r i)) =
    Direct.diag (tri A i) (Matrix.diagonal (r i)) * Direct.diag _ _
  rw [diag_mul,diag_mul,Matrix.mul_one,Matrix.one_mul,intertwine]

theorem perm_comm {d : ℕ} {B : Family 2 d} (b : Commute (B 0) (B 1)) (i j : Fin 2) :
    Commute (B i) (B j) := by
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact b
  · exact b.symm
  exact Commute.refl _

theorem eq_commuting (a : Commute (A 0) (A 1)) (r : Fin 2 → Vec k) :
    F (extend A r) = L (extend A r) := by
  apply commuting_rates
  intro i j
  change Direct.diag (A i) (Matrix.diagonal (r i)) * Direct.diag (A j) (Matrix.diagonal (r j)) =
    Direct.diag (A j) (Matrix.diagonal (r j)) * Direct.diag (A i) (Matrix.diagonal (r i))
  rw [diag_mul,diag_mul,(perm_comm a i j).eq,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp [mul_comm]

theorem planar (a : regular A) (l : commonLine A) :
    F A < L A ↔ ∃ σ : Equiv.Perm (Fin 2), crossTest (tri A ∘ σ) := by
  by_cases c : Commute (A 0) (A 1)
  · rw [commutes c]
    exact iff_of_false (fun t => Line.no_commute t c)
      (fun ⟨σ,h⟩ => h.2.1 (perm_comm c _ _))
  have e := similar (inverse_det (vu A)) (intertwine A)
  rw [e.1,e.2,(prove_lineTest _ (reg a) (upper_tri c l)).1]

theorem block (a : regular A) (l : commonLine A) (hk : 0 < k) (pr : ∀ i j, 0 < r i j) :
    F (extend A r) < L (extend A r) ↔
      ∃ σ : Equiv.Perm (Fin 2), crossTest (tri A ∘ σ) ∧ scalarTest (tri A ∘ σ) (r ∘ σ) := by
  by_cases c : Commute (A 0) (A 1)
  · rw [commutes c]
    exact iff_of_false (eq_commuting c r).not_lt
      (fun ⟨σ,h,_⟩ => h.2.1 (perm_comm c _ _))
  rw [(move A r).1,(move A r).2,(prove_lineTest _ (reg a) (upper_tri c l)).2 _ r hk pr]

abbrev σ₀ := Equiv.refl (Fin 2)
abbrev σ₁ := Equiv.swap (0 : Fin 2) 1

theorem perm_cases (σ : Equiv.Perm (Fin 2)) : σ = σ₀ ∨ σ = σ₁ := by
  have n : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  by_cases e : σ 0 = 0
  · left; ext i;fin_cases i <;> simp [σ₀,e,show σ 1 = 1 by omega]
  right
  ext i
  fin_cases i <;> simp [σ₁,show σ 0 = 1 by omega,show σ 1 = 0 by omega]

theorem unique {σ τ : Equiv.Perm (Fin 2)}
    (h : crossTest (A ∘ σ)) (k : crossTest (A ∘ τ)) : σ = τ := by
  have p := lt_of_le_of_lt (le_max_left _ _) h.1.1
  have q := lt_of_le_of_lt (le_max_left _ _) k.1.1
  rcases perm_cases σ with rfl|rfl <;> rcases perm_cases τ with rfl|rfl <;>
    first | rfl | (simp [σ₀,σ₁] at p q; exact (p.not_gt q).elim)

end LogTest
end FeedbackProof
end
