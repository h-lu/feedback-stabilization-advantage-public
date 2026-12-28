module

public import FeedbackRates.Proofs.BlockAction

/-!
# Strict rate tests with simultaneous scalar constraints

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Block
variable {A : Family m d} {r : Fin m → Vec k} {a b s t : ℝ} {w : Word m} {x : Vec d} {y : Vec k} {q : Bool}

variable [NeZero m] [NeZero d]

def size (q : Bool) (A : Family m d) (w : Word m) (x : Vec d) :=
  if q then ‖(prod A w).mulVec x‖ else op (fun v => ‖v‖) (prod A w)

omit [NeZero m] in
theorem size_nn (q : Bool) (A : Family m d) (w : Word m) (x : Vec d) : 0 ≤ size q A w x := by
  cases q
  · exact pi_norm.op_nn _
  exact norm_nonneg _

theorem radius_nn (q : Bool) (A : Family m d) : 0 ≤ radius q A := by
  cases q
  · exact L_nn _
  exact F_nn _

theorem unit_exists : ∃ x : Vec d, ‖x‖ = 1 :=
  ⟨_,pi_norm.unit (axis_ne 0)⟩

theorem radius_lt (ps : 0 < s) :
    radius q A < s ↔ ∀ x : Vec d, ‖x‖ = 1 → ∃ w : Word m, w ≠ [] ∧ size q A w x < s^w.length := by
  cases q
  · change L A < s ↔ _
    rw [L_iff pi_norm ps]
    exact ⟨fun h _ _ => h,fun h => unit_exists.elim fun x hx => h x hx⟩
  exact F_iff pi_norm ps

theorem op_test (P : Mat d) :
    op (fun v => ‖v‖) P < s ↔ ∀ x, ‖x‖ = 1 → ‖P.mulVec x‖ < s := by
  refine ⟨fun b x hx => lt_of_le_of_lt ((pi_norm.op_max P).2 ⟨x,hx,rfl⟩) b,fun b => ?_⟩
  obtain ⟨x,hx,e⟩ := (pi_norm.op_max P).1
  exact e.trans_lt (b x hx)

omit [NeZero m] in
theorem op_split (ps : 0 < s) :
    op (fun z => ‖z‖) (prod (extend A r) w) < s ↔
    op (fun z => ‖z‖) (prod A w) < s ∧ ∀ j, |side r w j| < s := by
  rw [op_test,op_test]
  constructor
  · intro b
    have test (x : Vec d) (hx : ‖x‖ = 1) := b _ (split_unit (k := k) hx)
    simp only [split_word,split_lt ps,Pi.one_apply,mul_one] at test
    obtain ⟨x,hx⟩ := unit_exists (d := d)
    exact ⟨fun v hv => (test v hv).1,(test x hx).2⟩
  rintro ⟨h,b⟩ z hz
  obtain ⟨x,y,rfl⟩ := split_vec z
  obtain ⟨hx,hy⟩ := (split_le zero_le_one).mp hz.le
  rw [split_word,split_lt ps]
  refine ⟨(pi_norm.apply_le _ _).trans_lt
    ((mul_le_of_le_one_right (pi_norm.op_nn _) hx).trans_lt ((op_test _).mpr h)),fun j => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hy j)).trans_lt (b j)

theorem test (ps : 0 < s) :
    radius q (extend A r) < s ↔
      ∀ x : Vec d, ‖x‖ = 1 → ∃ w : Word m, w ≠ [] ∧ size q A w x < s^w.length ∧
        ∀ j, |side r w j| < s^w.length := by
  cases q
  · change L (extend A r) < s ↔ _
    rw [L_iff pi_norm ps]
    constructor
    · rintro ⟨w,n,b⟩ x _
      exact ⟨w,n,(op_split (pow_pos ps _)).mp b⟩
    intro b
    obtain ⟨x,hx⟩ := unit_exists (d := d)
    obtain ⟨w,n,h⟩ := b x hx
    exact ⟨w,n,(op_split (pow_pos ps _)).mpr h⟩
  change F (extend A r) < s ↔ _
  rw [F_iff pi_norm ps]
  constructor
  · intro b x hx
    obtain ⟨w,n,h⟩ := b _ (split_unit (k := k) hx)
    rw [split_word,split_lt (pow_pos ps _)] at h
    exact ⟨w,n,h.1,by simpa using h.2⟩
  intro b z hz
  obtain ⟨x,y,rfl⟩ := split_vec z
  obtain ⟨hx,hy⟩ := (split_le zero_le_one).mp hz.le
  obtain ⟨u,hu,e⟩ : ∃ u : Vec d, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
    by_cases h : x = 0
    · obtain ⟨u,hu⟩ := unit_exists (d := d)
      exact ⟨u,hu,by simp [h]⟩
    exact ⟨_,pi_norm.unit h,(smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x).symm⟩
  obtain ⟨w,n,a,c⟩ := b u hu
  refine ⟨w,n,?_⟩
  rw [split_word,split_lt (pow_pos ps _)]
  constructor
  · rw [e,Matrix.mulVec_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt a
  intro j
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hy j)).trans_lt (c j)

theorem main_le (q : Bool) (A : Family m d) (r : Fin m → Vec k) :
    radius q A ≤ radius q (extend A r) := by
  by_contra! b
  have p := (radius_nn _ _).trans_lt b
  have f := (test p).mp b
  apply lt_irrefl (radius q A)
  apply (radius_lt p).mpr
  intro x hx
  obtain ⟨w,n,h,_⟩ := f x hx
  exact ⟨w,n,h⟩

end Block
end FeedbackProof
end
