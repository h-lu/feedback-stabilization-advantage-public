module

public import FeedbackRates.Proofs.DirectBlocks
public import FeedbackRates.Proofs.Diagonal

/-!
# A common killing prefix and a periodic test with an idempotent block

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Direct
open Block
variable {A : Family m d} {B : Family m k} {P : Mat d} {Q : Mat k} {x : Vec d} {y : Vec k} {s : ℝ}

theorem idem_pow (h : P^2 = P) {n : ℕ} (p : 0 < n) : P^n = P := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih (Nat.succ_pos _),← sq,h]

variable [NeZero m] [NeZero d] [NeZero k]

theorem killF (B : Family m k) {v : Word m} (hv : prod A v = 0) :
    F (pair A B) = F B := by
  apply le_antisymm _ ((le_max_right _ _).trans (lower _ _).1)
  by_contra! h
  let s := F (pair A B)
  have p : 0 < s := (F_nn _).trans_lt h
  apply lt_irrefl s
  apply (F_iff pi_norm p).mpr
  intro z _
  obtain ⟨x,y,rfl⟩ := split_vec z
  obtain ⟨σ,g⟩ := (F_decay pi_norm p).mp h ((prod B v).mulVec y)
  obtain ⟨n,b,l⟩ := ((g.eventually_lt_const (pow_pos p v.length)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨v ++ first σ n,List.length_pos_iff.mp (by simp;omega),?_⟩
  simpa [pair_act,prod_act,hv,norm_append,pow_add] using (div_lt_iff₀ (pow_pos p _)).mp b

theorem periodic {v : Word m} (hv : v ≠ []) (p : prod A v ^ 2 = prod A v)
    (b : rho (prod B v) < s ^ v.length) (a : 1 < s) : L (pair A B) < s := by
  have ps : 0 < s := zero_lt_one.trans a
  have pv : 1 < s ^ v.length := one_lt_pow₀ a (List.length_pos_iff.mpr hv).ne'
  obtain ⟨j,e⟩ := pow_unbounded_of_one_lt (op (fun x => ‖x‖) (prod A v)) pv
  obtain ⟨n,h,l,t⟩ := (((rho_limit (prod B v)).eventually_lt_const b).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop j))).exists
  apply (L_iff pi_norm ps).mpr
  refine ⟨repeatWord v n,List.length_pos_iff.mp (by
    rw [repeat_length]; exact Nat.mul_pos (List.length_pos_iff.mpr hv) l),?_⟩
  rw [pair_prod,diag_op,prod_repeat,prod_repeat,idem_pow p l,repeat_length,pow_mul]
  exact max_lt_iff.mpr ⟨e.trans_le (pow_le_pow_right₀ pv.le t),
    (root_lt (pi_norm.op_nn _) (zero_le_one.trans pv.le) l).mp h⟩

end Direct
end FeedbackProof
end
