module

public import FeedbackRates.Proofs.DividedEntries

/-!
# Simultaneous small residues in the bidegree box

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

open Real (sqrt)

abbrev Index (L R : ℕ) := Fin R × Fin L × Fin L × Fin L

def entry (w : ι → Cell) (i : ι) (t : Index L R) : ℝ :=
  (part (term (w i) t.2.1.val t.1.val) t.2.2.1.val t.2.2.2.val : ℝ)

def size (G : ℕ) (t : Index L R) : ℝ := divisor (G+1) t.2.1.val t.1.val

theorem size_pos (G : ℕ) (t : Index L R) : 0 < size G t := Nat.cast_pos.mpr (divisor_pos ..)

omit [Fintype ι] in
theorem entry_bound (b : ∀ i, box T (w i)) (i : ι) (t : Index L R)
    (v : 5*(T:ℝ)+((L:ℝ)+R)*(8*√((G:ℝ)+1)+8) ≤ U) :
    |entry w i t| ≤ size G t * exp U := by
  apply (((term_box (b i) t.2.1.val t.1.val) _ _).1.trans (magnitude (G+1) _ _ T)).trans
  apply mul_le_mul_of_nonneg_left _ (size_pos G t).le
  rw [Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr t.2.1.isLt.le) (Nat.cast_le.mpr t.1.isLt.le))
    (by positivity))) v

theorem small_residue (a : ι → ℤ)
    (h : ∀ t : Index L R, |∑ i, (a i:ℝ) * (entry w i t / (size G t * exp U))| ≤
      exp (-(17*U))) (p : 0 < U) :
    near w a G L R := by
  intro e l j m u r v y
  let t : Index L R := (⟨e,l⟩,⟨j,m⟩,⟨u,r⟩,⟨v,y⟩)
  have d := size_pos G t
  have g := h t
  simp only [mul_div_assoc',← Finset.sum_div,abs_div,abs_of_pos (mul_pos d (Real.exp_pos U))] at g
  rw [expression,Int.cast_sum]
  simp only [Int.cast_mul]
  apply ((div_le_iff₀ (mul_pos d (Real.exp_pos U))).mp g).trans_lt
  change exp _ * (size G t * exp U) < size G t
  rw [mul_left_comm,← Real.exp_add]
  exact mul_lt_of_lt_one_right d (Real.exp_lt_one_iff.mpr (by linarith))

theorem obtain_near (b : ∀ i, box T (w i)) (h : 1 ≤ H)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (d : 1 ≤ K)
    (cards : 24*(R*(L*(L*L)))*K < Fintype.card ι)
    (v : 5*(T:ℝ)+((L:ℝ)+R)*(8*√((G:ℝ)+1)+8) ≤ K*H) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ (∀ i, |(a i:ℝ)| ≤ exp H) ∧ near w a G L R := by
  let f := Fintype.equivFin (Index L R)
  have d' : 1 ≤ (K:ℝ) := by exact_mod_cast d
  have n : 24*Fintype.card (Index L R)*K < Fintype.card ι := by
    simpa only [Index,Fintype.card_prod,Fintype.card_fin] using cards
  obtain ⟨c,m,z,u,x⟩ := pigeon h num d' n
    (fun t i => entry w i (f.symm t) / (size G (f.symm t) * exp (K*H))) (by
      intro t i
      have a := mul_pos (size_pos G (f.symm t)) (Real.exp_pos (K*H))
      rw [abs_div,abs_of_pos a]
      exact (div_le_one a).mpr (entry_bound b i (f.symm t) v))
  unfold Zval at z
  choose a y using z
  have r : c = fun i => (a i:ℝ) := funext y
  rw [r] at m u x
  refine ⟨a,fun e => m (funext fun i => by simp [e]),u,small_residue (U:=K*H) a ?_ (by positivity)⟩
  exact fun t => by simpa only [Equiv.symm_apply_apply] using x (f t)
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
