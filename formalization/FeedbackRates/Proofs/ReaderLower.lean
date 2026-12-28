module

public import FeedbackRates.Proofs.ReaderAction
public import FeedbackRates.Proofs.Invariant

/-!
# Individual and common obstructions to contraction in a surviving block

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

namespace Reader

variable [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (U : Reader m S I) {r : J → ℝ} {A : J → I → Mat d}
  [NeZero m] [NeZero (size S J d)]

theorem lowerF (j : J) (hr : 0 < r j) (x : Vec d)
    (b : ∀ v, 1 ≤ ‖(play (A j) v).mulVec x‖) :
    r j ≤ F (U.lift r A) := by
  apply away (x := spot U.root (fun _ : J => x)) pi_norm hr zero_lt_one
  intro w
  rw [act,norm_spot,one_mul]
  apply le_trans _ (norm_le_pi_norm _ j)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)]
  exact le_mul_of_one_le_right (pow_pos hr _).le (b _)

theorem lowerL (j : J) (hr : 0 < r j) (C : ℝ)
    (b : ∀ v, ∃ x : Vec d, ‖x‖ ≤ C ∧ 1 ≤ ‖(play (A j) v).mulVec x‖) :
    r j ≤ L (U.lift r A) := by
  by_contra! h
  obtain ⟨s,⟨ps,σ,c,pc,e⟩,w⟩ := common_below pi_norm h
  obtain ⟨n,q⟩ := (geometric_lt ps.le w (c*C)).exists
  let v := first σ n
  obtain ⟨x,a,u⟩ := b (U.run U.root v)
  have pC := (norm_nonneg _).trans a
  have b' := e (spot U.root (fun _ : J => x)) n
  simp only [act,norm_spot,length_first] at b'
  have z := (norm_le_pi_norm _ j).trans b'
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)] at z
  apply q.not_ge
  calc
    _ ≤ _ := le_mul_of_one_le_right (pow_pos hr n).le u
    _ ≤ _ := z
    _ ≤ c * s ^ n * C := mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg pC).mpr fun _ => a) (by positivity)
    _ = _ := by ring

end Reader

end Stack
end FeedbackProof
end
