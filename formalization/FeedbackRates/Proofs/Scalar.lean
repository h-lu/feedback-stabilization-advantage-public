module

public import FeedbackRates.Proofs.BlockTests

/-!
# Signs, vanishing coordinates and a common scalar block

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

theorem together (q : Bool) (A : Family m d) (k : ℕ) (ps : 0 < s) :
    radius q (extend A (fun _ (_ : Fin k) => s)) ≤ max (radius q A) s := by
  by_contra! b
  obtain ⟨a,h⟩ := max_lt_iff.mp b
  apply lt_irrefl (radius q (extend A (fun _ (_ : Fin k) => s)))
  apply (test (ps.trans h)).mpr
  intro x hx
  obtain ⟨w,n,l⟩ := (radius_lt (ps.trans h)).mp a x hx
  refine ⟨w,n,l,fun _ => ?_⟩
  simpa [side,List.map_const',abs_of_pos (pow_pos ps w.length)] using
    pow_lt_pow_left₀ h ps.le (List.length_pos_iff.mpr n).ne'

theorem single (q : Bool) (A : Family m d) (ps : 0 < s) :
    radius q (extend A (fun _ (_ : Fin 1) => s)) = max (radius q A) s := by
  apply le_antisymm (together q A 1 ps) (max_le (main_le q A _) _)
  by_contra! b
  obtain ⟨x,hx⟩ := unit_exists (d := d)
  obtain ⟨w,_,_,p⟩ := (test ps).mp b x hx
  simpa [side,List.map_const',abs_of_pos (pow_pos ps w.length)] using p 0

theorem equal_of_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ s : ℝ, 0 < s → (x < s ↔ y < s)) : x = y := by
  rcases lt_trichotomy x y with b|b|b
  · exact (lt_irrefl _ ((h _ (hx.trans_lt b)).mp b)).elim
  · exact b
  exact (lt_irrefl _ ((h _ (hy.trans_lt b)).mpr b)).elim

theorem sign (q : Bool) (A : Family m d) (r : Fin m → Vec k) :
    radius q (extend A r) = radius q (extend A (fun i j => |r i j|)) := by
  have eq (w : Word m) (j) : |side (fun i j => |r i j|) w j| = |side r w j| := by
    induction w with
    | nil => simp [side]
    | cons i w ih =>
      simp only [side,List.map_cons,List.prod_cons,abs_mul,abs_abs] at ih ⊢
      rw [ih]
  apply equal_of_lt (radius_nn _ _) (radius_nn _ _)
  intro t pt
  simp only [test pt,eq]

theorem small (h : radius q A < s) (x : Vec d) (hx : ‖x‖ = 1) (D : ℝ) (pd : 0 ≤ D) :
    ∃ w : Word m, D * size q A w x < s^w.length := by
  cases q
  · obtain ⟨a,⟨pa,σ,C,_,b⟩,lt⟩ := common_below pi_norm (A := A) (r := s) h
    obtain ⟨n,l⟩ := (geometric_lt pa.le lt (D*C)).exists
    refine ⟨first σ n,?_⟩
    rw [length_first]
    rw [mul_assoc] at l
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pi_norm.op_le _ (fun y => b y n)) pd) l
  obtain ⟨a,ha,C,_,b⟩ := uniform_below pi_norm (A := A) (r := s) h
  obtain ⟨σ,v⟩ := b x
  obtain ⟨n,l⟩ := (geometric_lt ha.1.le ha.2 (D*C)).exists
  refine ⟨first σ n,?_⟩
  rw [length_first]
  have e := v n
  simp only [hx,mul_one] at e
  rw [mul_assoc] at l
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left e pd) l

theorem erase (q : Bool) (A : Family m d) (r : Vec m) (h : ∃ i, r i = 0) :
    radius q (extend A (fun i (_ : Fin 1) => r i)) = radius q A := by
  obtain ⟨i,hi⟩ := h
  refine le_antisymm ?_ (main_le _ _ _)
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  have ps := (radius_nn _ _).trans_lt hs
  apply le_of_lt
  apply (test ps).mpr
  intro x hx
  obtain ⟨w,b⟩ := small hs x hx (op (fun y => ‖y‖) (A i)/s) (div_nonneg (pi_norm.op_nn _) ps.le)
  rw [div_mul_eq_mul_div,div_lt_iff₀ ps] at b
  refine ⟨w ++ [i],by simp,?_,fun j => ?_⟩
  · simp only [List.length_append,List.length_singleton,pow_succ]
    apply lt_of_le_of_lt _ b
    cases q
    · simpa [size,prod_append] using pi_norm.op_mul (A i) (prod A w)
    simpa [size,prod_append,← Matrix.mulVec_mulVec] using pi_norm.apply_le (A i) ((prod A w).mulVec x)
  rw [side_append]
  simpa [side,hi] using pow_pos ps (w ++ [i]).length

end Block

theorem prove_scalarRules :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (feedback : Bool),
    (∀ (k : ℕ) (r : Fin m → Fin k → ℝ),
      radius feedback (extend A r) = radius feedback (extend A (fun i j => |r i j|))) ∧
    (∀ (r : Fin m → ℝ), (∃ i, r i = 0) →
      radius feedback (extend A (fun i (_ : Fin 1) => r i)) = radius feedback A) ∧
    ∀ s : ℝ, 0 < s →
      radius feedback (extend A (fun _ (_ : Fin 1) => s)) = max (radius feedback A) s := by
  intro m d hm hd A q
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨fun _ => Block.sign q A,Block.erase q A,fun _ => Block.single q A⟩

end FeedbackProof
end
