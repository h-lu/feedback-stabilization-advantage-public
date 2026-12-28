module

public import FeedbackRates.Proofs.ClausFamily

/-!
# Open-loop rate of the six-dimensional construction

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Claus
open Hist Pivot
variable (K : Kit k) (e : ℕ) (w : Word k)

variable {z : Vec 6}
local notation "A" => assemble K z

theorem balanced (qz : z 5 = 1) (i : Fin (k+2)) : A i 0 0 * A i 5 5 = 1 := by
  induction i using cases3 with
  | tile i => simp [(zero_lt_one.trans (xp K i)).ne']
  | expand => simp [xdiag,(pos K).ne']
  | collapse => simp [ydiag K qz,(pos K).ne']

theorem ends (qz : z 5 = 1) (u : Word (k+2)) :
    0 < prod A u 5 5 ∧ 0 < prod A u 0 0 ∧ prod A u 0 0 * prod A u 5 5 = 1 := by
  induction u with
  | nil => simp
  | cons i u h =>
    have a := triangular_prod (triangular K z) u
    have b : (A i).IsUpperTriangular := fun _ _ t => triangular K z i _ _ t
    rw [prod_cons,diagonal_mul a b,diagonal_mul a b,mul_mul_mul_comm _ (A i 0 0),
      balanced K qz,h.2.2]
    exact ⟨mul_pos h.1 (diag_pos K qz _ _),mul_pos h.2.1 (diag_pos K qz _ _),one_mul _⟩

theorem large_end (qz : z 5 = 1) (u : Word (k+2)) :
    1 ≤ prod A u 5 5 ∨ 1 ≤ prod A u 0 0 := by
  obtain ⟨p,q,t⟩ := ends K qz u
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left h.1 q]

theorem pair_diag (qz : z 5 = 1) (j : Fin 6) :
    |prod A [alpha k,beta k] j j| ≤ 1 := by
  have a : (A (alpha k)).IsUpperTriangular := fun _ _ t => triangular K z _ _ _ t
  have b : (A (beta k)).IsUpperTriangular := fun _ _ t => triangular K z _ _ _ t
  rw [prod_cons,prod_cons,prod_nil,Matrix.one_mul,diagonal_mul b a,as_X,as_Y,
    xdiag,ydiag K qz]
  have v := pos K
  have g := (inv_lt_one_of_one_lt₀ (big K)).le
  have t := (mul_le_of_le_one_left (inv_nonneg.mpr v.le) g).trans g
  by_cases x : j = 0
  · simp [x,v.ne']
  by_cases y : j = 5
  · simp [y,v.ne']
  rwa [ite_eq_right x,ite_eq_right y,abs_of_pos (by positivity)]

theorem rate (qz : z 5 = 1) : L A = 1 := by
  apply le_antisymm
  · have b := triangular_L (triangular K z) _ zero_le_one (pair_diag K qz)
    change L A ^ 2 ≤ 1 at b
    nlinarith
  apply diagonal_lower zero_lt_one
  intro u
  rw [one_pow]
  rcases large_end K qz u with a|a
  · exact ⟨5,a.trans (le_abs_self _)⟩
  exact ⟨0,a.trans (le_abs_self _)⟩

end Claus
end FeedbackProof
end
