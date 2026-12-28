module

public import FeedbackRates.Proofs.ReaderLower

/-!
# Upper bounds after a common synchronization prefix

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
  {U : Reader m S I} {r : J → ℝ} {A : J → I → Mat d}
  [NeZero m] [NeZero (size S J d)] {q : ℝ}

theorem prefix_cost {q s : ℝ} (pq : 0 < q) (h : q < s) (C : ℝ) (n : ℕ) {l : ℕ} (pl : 0 < l) :
    ∃ t : ℕ, 0 < t ∧ C * q^(t*l) < s^(n+t*l) := by
  have ps := pq.trans h
  obtain ⟨t,a,b⟩ := ((geometric_lt (pow_pos pq l).le (pow_lt_pow_left₀ h pq.le pl.ne')
    (C/s^n)).and (eventually_gt_atTop 0)).exists
  refine ⟨t,b,?_⟩
  rw [div_mul_eq_mul_div,(div_lt_iff₀ (pow_pos ps n)),← pow_mul,← pow_mul,mul_comm _ (s^n),
    ← pow_add,Nat.mul_comm l] at a
  exact a

theorem upperL (g : U.Good l) (hr : ∀ j, 0 < r j) (pq : 0 < q) (w : Word m)
    (b : ∀ x, ∃ y : J → Vec d, (prod (U.lift r A) w).mulVec x = spot U.root y ∧
      ∀ j, y j ≠ 0 → r j ≤ q) :
    L (U.lift r A) ≤ q := by
  by_contra! h
  let B := U.lift r A
  let C := op (fun z => ‖z‖) (prod B w)
  obtain ⟨t,pt,a⟩ := prefix_cost pq h C w.length (l := 1) one_pos
  rw [mul_one] at a
  let v := List.replicate t (0 : Fin m)
  have e : (w ++ v).length = w.length+t := by simp [v]
  apply lt_irrefl (L B)
  apply (L_iff pi_norm (pq.trans h)).mpr
  refine ⟨w ++ v,List.length_pos_iff.mp (e.symm ▸ Nat.add_pos_right _ pt),?_⟩
  rw [e]
  apply lt_of_le_of_lt _ a
  apply pi_norm.op_le
  intro x
  obtain ⟨y,u,s⟩ := b x
  obtain ⟨_,c⟩ := U.idle_word g t
  have z := pi_norm.apply_le (prod B w) x
  change ‖(prod (U.lift r A) w).mulVec x‖ ≤ C * ‖x‖ at z
  rw [u,norm_spot] at z
  change ‖(prod (U.lift r A) (w ++ List.replicate t 0)).mulVec x‖ ≤ C * q^t * ‖x‖
  rw [prod_act,u,act,norm_spot,c,List.length_replicate]
  have pC : 0 ≤ C := pi_norm.op_nn _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [play,Matrix.one_mulVec,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (hr _) _)]
  by_cases o : y j = 0
  · rw [o,norm_zero,mul_zero];positivity
  calc
    _ ≤ q^t * (C * ‖x‖) := mul_le_mul (pow_le_pow_left₀ (hr j).le (s j o) _)
      ((norm_le_pi_norm y j).trans z) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem upperF (g : U.Good l) (pl : 0 < l) (hr : ∀ j, 0 < r j) (pq : 0 < q)
    (b : ∀ x, ∃ w y C, (prod (U.lift r A) w).mulVec x = spot U.root y ∧ 0 ≤ C ∧
      ∀ t, ∃ v : List I, v.length = t ∧ ∀ j,
        r j ^ (t*l) * ‖(play (A j) v).mulVec (y j)‖ ≤ C*q^(t*l)) :
    F (U.lift r A) ≤ q := by
  by_contra! h
  apply lt_irrefl (F (U.lift r A))
  apply (F_iff pi_norm (pq.trans h)).mpr
  intro x _
  obtain ⟨w,y,C,e,pC,u⟩ := b x
  obtain ⟨t,pt,a⟩ := prefix_cost pq h C w.length pl
  obtain ⟨v,f,s⟩ := u t
  obtain ⟨z,hz,_,c⟩ := U.compile g v
  rw [f] at hz
  have o : (w ++ z).length = w.length+t*l := by rw [List.length_append,hz]
  refine ⟨w ++ z,List.length_pos_iff.mp (o.symm ▸ Nat.add_pos_right _ (Nat.mul_pos pt pl)),?_⟩
  simp only [o,prod_act,e,act,norm_spot,c,hz]
  apply lt_of_le_of_lt _ a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (hr _) _)]
  exact s j

end Reader

end Stack
end FeedbackProof
end
