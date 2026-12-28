module

public import FeedbackRates.Proofs.DirectRates
public import FeedbackRates.Proofs.IdleCode

/-!
# Regrouping two classes of letters without changing the diagonal product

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

theorem diag_repeat (u : upper A) (w : Word m) (n : ℕ) (i : Fin d) :
    prod A (repeatWord w n) i i = prod A w i i ^ n := by
  rw [prod_repeat]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,diagonal_mul _ (triangular_prod u _),ih,pow_succ]
    rw [← prod_repeat]
    exact triangular_prod u _

theorem regroup_diag (u : upper A) {v w t : Word m} (a : (v ++ w).Perm t) (n : ℕ) (i : Fin d) :
    prod A (repeatWord v n ++ repeatWord w n) i i = prod A t i i ^ n := by
  have e : prod A (v ++ w) i i = prod A t i i := by
    rw [diagonal_prod u,diagonal_prod u]
    exact (a.map _).prod_eq
  rw [← e,prod_append,diagonal_mul (triangular_prod u _) (triangular_prod u _),
    diag_repeat u,diag_repeat u,prod_append,diagonal_mul (triangular_prod u _)
      (triangular_prod u _),mul_pow]

theorem constant_prod (w : Word m) (h : ∀ i ∈ w, A i = P) :
    prod A w = P^w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [prod_cons,ih (fun j g => h j (by simp [g])),h i (by simp),List.length_cons,pow_succ]

variable [NeZero m]

def select (i : Fin m) : Fin 2 := if i = 0 then 0 else 1

theorem grouped {T : Family 2 d} {n : ℕ} (p : T 0 ^ 2 = T 0) (q : T 1 ^ n = 1)
    (hn : 0 < n) (t : Word m) :
    ∃ v w : Word m, (v ++ w).Perm t ∧
      let R := prod (T ∘ select) (repeatWord v n ++ repeatWord w n)
      R^2 = R := by
  let f (i : Fin m) := decide (i = 0)
  let v := t.filter f
  let w := t.filter (fun i => !f i)
  have a : prod (T ∘ select) v = T 0 ^ v.length := by
    apply constant_prod
    intro i h
    have z := of_decide_eq_true (List.mem_filter.mp h).2
    simp [select,z]
  have b : prod (T ∘ select) w = T 1 ^ w.length := by
    apply constant_prod
    intro i h
    have z : i ≠ 0 := by simpa [f] using (List.mem_filter.mp h).2
    simp [select,z]
  refine ⟨v,w,List.filter_append_perm f t,?_⟩
  dsimp only
  rw [prod_append,prod_repeat,prod_repeat,a,b,pow_right_comm (T 1),q,one_pow,Matrix.one_mul]
  by_cases l : v.length = 0
  · simp [l]
  rw [idem_pow p (Nat.pos_of_ne_zero l),idem_pow p hn,p]

variable [NeZero d] [NeZero k]

theorem synchronized {T : Family 2 d} {n : ℕ} (p : T 0 ^ 2 = T 0) (q : T 1 ^ n = 1)
    (hn : 0 < n) (u : upper B) (l : L B = 1) :
    L (pair (T ∘ select) B) = 1 := by
  refine le_antisymm ?_ (l.ge.trans ((le_max_right _ _).trans (lower _ _).2))
  by_contra! h
  let s := L (pair (T ∘ select) B)
  have hs : 1 < s := h
  obtain ⟨t,b,r⟩ := (L_iff eucl_norm (zero_lt_one.trans hs)).mp (l.trans_lt hs)
  obtain ⟨v,w,e,j⟩ := grouped p q hn t
  have a : (repeatWord v n ++ repeatWord w n).length = t.length*n := by
    rw [List.length_append,repeat_length,repeat_length,← Nat.add_mul,← List.length_append,e.length_eq]
  apply lt_irrefl s
  apply periodic (B := B) _ j _ hs
  · exact List.length_pos_iff.mp (a.symm ▸ Nat.mul_pos (List.length_pos_iff.mpr b) hn)
  rw [a,pow_mul]
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ r (eucl_norm.op_nn _) hn.ne')
  apply triangular_rho (triangular_prod u _) (pow_nonneg (eucl_norm.op_nn _) _)
  intro i
  rw [regroup_diag u e,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (op_entry _ _ _) _

end Direct
end FeedbackProof
end
