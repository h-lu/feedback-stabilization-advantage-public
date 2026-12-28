module

public import FeedbackRates.Proofs.RefinedLoss

/-!
# Weighted moment selection with a logarithmic loss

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

namespace Refined
open Real (sqrt)
variable {C : ℕ}

omit [Fintype ι] in
theorem charged (b : ∀ i, box T (w i)) (i : ι) (t : Index L R)
    (v : 5*(T:ℝ)+((L:ℝ)+R)*(2*log ((G:ℝ)+1)+8) ≤ U) :
    |entry w i t| ≤ size G t * exp U := by
  apply (((term_box (b i) t.2.1.val t.1.val) _ _).1.trans (scaled (Nat.succ_pos G) _ _ T)).trans
  apply mul_le_mul_of_nonneg_left _ (size_pos G t).le
  rw [Real.exp_le_exp,Nat.cast_succ]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr t.2.1.isLt.le) (Nat.cast_le.mpr t.1.isLt.le))
    (by have r := Real.log_nonneg (show (1:ℝ) ≤ G+1 by simp); positivity))) v

theorem choose_arrays (b : ∀ i, box T (w i)) (h : 1 ≤ H)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (d : 1 ≤ K)
    (cards : 24*(R*(L*(L*L)))*K < Fintype.card ι)
    (v : 5*(T:ℝ)+((L:ℝ)+R)*(2*log ((G:ℝ)+1)+8) ≤ K*H) :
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
      exact (div_le_one a).mpr (charged b i (f.symm t) v))
  unfold Zval at z
  choose a y using z
  have r : c = fun i => (a i:ℝ) := funext y
  rw [r] at m u x
  refine ⟨a,fun e => m (funext fun i => by simp [e]),u,small_residue (U:=K*H) a ?_ (by positivity)⟩
  exact fun t => by simpa only [Equiv.symm_apply_apply] using x (f t)

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
