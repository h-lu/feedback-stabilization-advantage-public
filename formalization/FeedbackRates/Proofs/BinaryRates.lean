module

public import FeedbackRates.Proofs.BinaryWords

/-!
# Transfer of both rates through the binary prefix code

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Bits
variable {A : Family (k+2) d} {q : Fin (k+1)}

variable [NeZero d]

theorem feedback (h : F A = 1) : F (prefixPair A) = 1 := by
  apply le_antisymm
  · by_contra! b
    let r := F (prefixPair A)
    have p : 0 < r := zero_lt_one.trans b
    apply lt_irrefl r
    apply (F_iff pi_norm p).mpr
    intro x _
    obtain ⟨y,e⟩ := to_root A x
    obtain ⟨σ,s⟩ := (F_decay pi_norm p).mp (show F A < r by rwa [h]) y
    obtain ⟨v,_,a⟩ := decay_contract p s
    obtain ⟨w,l,u⟩ := encode A v
    refine ⟨0 :: w,List.cons_ne_nil _ _,?_⟩
    simp only [prod_cons,← Matrix.mulVec_mulVec,e,u,place_norm]
    exact a.trans_le (pow_le_pow_right₀ b.le (l.trans (Nat.le_succ _)))
  obtain ⟨x,u,e⟩ := (le_F_iff pi_norm zero_le_one).mp h.ge
  apply (le_F_iff pi_norm zero_le_one).mpr
  refine ⟨place 0 x,by simpa using u,fun w _ => ?_⟩
  obtain ⟨v,p,_,a⟩ := decode A w
  simp only [a,place_norm,one_pow]
  by_cases z : v = []
  · simpa [z] using u.ge
  simpa using e v z

theorem lower (h : 1 ≤ L A) : root (k+1) (L A) ≤ L (prefixPair A) := by
  let r := root (k+1) (L A)
  have hr : 1 ≤ r := (le_root (L_nn A) zero_le_one (by omega)).mpr (by simpa)
  by_contra! b
  obtain ⟨y,hy⟩ := Block.unit_exists (d := (k+1)*d)
  obtain ⟨w,t⟩ := Block.small (q := false) (A := prefixPair A) b y hy (r^k)
    (pow_nonneg (zero_le_one.trans hr) _)
  obtain ⟨v,p,l,e⟩ := decode A w
  have c : op (fun x => ‖x‖) (prod A v) ≤ op (fun x => ‖x‖) (prod (prefixPair A) w) := by
    obtain ⟨x,u,a⟩ := (pi_norm.op_max (prod A v)).1
    exact (pi_norm.op_max _).2 ⟨place 0 x,by rwa [place_norm],by rw [e,place_norm,a]⟩
  apply t.not_ge
  calc
    r ^ w.length ≤ r ^ ((k+1)*v.length+k) :=
      pow_le_pow_right₀ hr (l.trans (Nat.add_le_add_left (Nat.le_of_lt_succ p.isLt) _))
    _ = r^k * L A ^ v.length := by
      rw [pow_add,pow_mul,show r^(k+1) = L A from pow_root (L_nn A) (by omega),mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((L_pow A pi_norm v).trans c)
      (pow_nonneg (zero_le_one.trans hr) _)

theorem upper (h : L A = 1) : L (prefixPair A) ≤ 1 := by
  by_contra! b
  let r := L (prefixPair A)
  let D := op (fun x => ‖x‖) (prefixPair A 0)
  have pd : 0 ≤ D := pi_norm.op_nn _
  obtain ⟨y,hy⟩ := Block.unit_exists (d := d)
  obtain ⟨v,t⟩ := Block.small (q := false) (A := A) (s := r) (by simpa [radius,h] using b)
    y hy D pd
  obtain ⟨w,l,u⟩ := encode A v
  apply lt_irrefl r
  apply (L_iff pi_norm (zero_lt_one.trans b)).mpr
  refine ⟨0 :: w,List.cons_ne_nil _ _,lt_of_le_of_lt ?_
    (t.trans_le (pow_le_pow_right₀ b.le (l.trans (Nat.le_succ _))))⟩
  apply pi_norm.op_le
  intro x
  obtain ⟨z,e⟩ := to_root A x
  simp only [prod_cons,← Matrix.mulVec_mulVec,e,u,place_norm]
  have hz : ‖z‖ ≤ D * ‖x‖ := by
    have a := pi_norm.apply_le (prefixPair A 0) x
    rwa [e,place_norm] at a
  rw [mul_comm D,mul_assoc]
  exact (pi_norm.apply_le _ z).trans (mul_le_mul_of_nonneg_left hz (pi_norm.op_nn _))

theorem rates (h : F A = 1) :
    F (prefixPair A) = 1 ∧ root (k+1) (L A) ≤ L (prefixPair A) ∧
    (L A = 1 ↔ L (prefixPair A) = 1) := by
  have f := feedback h
  have l := h.ge.trans (F_le_L A)
  have b := lower l
  refine ⟨f,b,fun e => le_antisymm (upper e) (f.ge.trans (F_le_L _)),fun e => ?_⟩
  have a := pow_le_pow_left₀ (root_nn (L_nn A) _) (b.trans e.le) (k+1)
  rw [pow_root (L_nn A) (by omega),one_pow] at a
  exact le_antisymm a l

end Bits
end FeedbackProof
end
