module

public import FeedbackRates.Proofs.Dual
public import FeedbackRates.Proofs.UnitPlane

/-!
# Scalar extensions with vanishing columns and a singular plane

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

theorem replace {v : Fin m → Vec k} (ps : 0 < s)
    (good : ∀ j, (∀ i, v i j = r i j) ∨ (∃ i, r i j = 0)) (b : L (extend A v) < s) :
    L (extend A r) < s := by
  let u : Word m := List.ofFn id
  have ne : u ≠ [] := List.length_pos_iff.mp (by simpa [u] using NeZero.pos m)
  let D := op (fun x => ‖x‖) (prod (extend A r) u) + 1
  have pd : 0 < D := by unfold D; exact add_pos_of_nonneg_of_pos (pi_norm.op_nn _) zero_lt_one
  have bu : op (fun x => ‖x‖) (prod (extend A r) u) < D := by unfold D; linarith
  obtain ⟨a,c⟩ := (op_split pd).mp bu
  obtain ⟨x,hx⟩ := unit_exists (d := d+k)
  obtain ⟨w,le⟩ := small (A := extend A v) (q := false) b x hx (D/s^u.length) (by positivity)
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm D,← lt_div_iff₀ pd] at le
  let E := s^w.length * s^u.length / D
  have pe : 0 < E := by unfold E; positivity
  obtain ⟨f,g⟩ := (op_split (w := w) (A := A) (r := v) pe).mp le
  have e : s^(w ++ u).length = D * E := by
    rw [List.length_append,pow_add,mul_comm D]
    exact (div_mul_cancel₀ _ pd.ne').symm
  apply (L_iff pi_norm ps).mpr
  refine ⟨w ++ u,by simp [ne],?_⟩
  rw [e,op_split (mul_pos pd pe),prod_append]
  refine ⟨(pi_norm.op_mul _ _).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a.le f (pi_norm.op_nn _) pd),fun j => ?_⟩
  rw [side_append,abs_mul,mul_comm]
  rcases good j with h|⟨i,hi⟩
  · have eq : side r w j = side v w j := by unfold side; simp_rw [h]
    rw [eq]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (c j).le (g j) (abs_nonneg _) pd
  have z : side r u j = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩)
  simpa [z] using mul_pos pd pe

theorem arbitrary_nonnegative (h : ∀ i j, 0 ≤ r i j) (e : ∀ c, F (scale A c) = L (scale A c)) :
    F (extend A r) = L (extend A r) := by
  classical
  refine (F_le_L _).antisymm ?_
  apply le_of_forall_gt_imp_ge_of_dense
  intro s ls
  have ps := (F_nn _).trans_lt ls
  let v (i : Fin m) (j : Fin k) := if ∃ a, r a j = 0 then s/2 else r i j
  have pv (i j) : 0 < v i j := by
    unfold v
    split_ifs with z
    · positivity
    exact (h i j).lt_of_ne fun eq => z ⟨i,eq.symm⟩
  apply le_of_lt
  apply replace (v := v) ps
  · intro j
    by_cases z : ∃ i, r i j = 0
    · exact Or.inr z
    exact Or.inl (fun i => by simp [v,z])
  rw [← scalar_equality pv e]
  apply (test (q := true) ps).mpr
  intro x hx
  obtain ⟨w,n,b,good⟩ := (test (q := true) (r := r) (A := A) ps).mp ls x hx
  refine ⟨w,n,b,fun j => ?_⟩
  by_cases z : ∃ i, r i j = 0
  · simpa [side,v,z,List.map_const',abs_of_pos (pow_pos (half_pos ps) w.length)] using
      pow_lt_pow_left₀ (half_lt_self ps) (half_pos ps).le (List.length_pos_iff.mpr n).ne'
  simpa [side,v,z] using good j

theorem arbitrary (r : Fin m → Vec k) (e : ∀ c, F (scale A c) = L (scale A c)) :
    F (extend A r) = L (extend A r) :=
  (sign true A r).trans ((arbitrary_nonnegative (fun _ _ => abs_nonneg _) e).trans (sign false A r).symm)

end Block

theorem prove_singularBlocks :
  ∀ (m k : ℕ), 0 < m → ∀ (A : Family m 2) (r : Fin m → Fin k → ℝ),
    ¬ regular A → F (extend A r) = L (extend A r) := by
  intro m k hm A r h
  let : NeZero m := ⟨hm.ne'⟩
  apply Block.arbitrary
  intro c
  apply (F_le_L _).eq_or_lt.elim id
  intro lt
  exfalso
  apply h
  intro i z
  apply gap_regular lt i
  simp [scale,z]

end FeedbackProof
end
