module

public import FeedbackRates.Proofs.Invariant

/-!
# Uniform detection of cone preserving maps by an interior vector

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open scoped Matrix.Norms.Operator
variable {K : Set (Vec d)} {u : Vec d}

theorem cone_detect (hu : u ∈ interior K) (pointed : ∀ x ∈ K, -x ∈ K → x = 0)
    {P : Mat d} (hP : MapsTo P.mulVec K K) (e : P.mulVec u = 0) : P = 0 := by
  obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨t,ht,bt⟩ := exists_pos_mul_lt he ‖x‖
  have inside (y : Vec d) (hy : ‖y‖ = ‖x‖) : t • P.mulVec y ∈ K := by
    have h : u + t • y ∈ K := by
      apply hball
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hy,Real.norm_eq_abs,
        abs_of_pos ht,mul_comm]
      exact bt
    simpa [Matrix.mulVec_add,Matrix.mulVec_smul,e] using hP h
  have hz := pointed _ (inside x rfl) (by simpa [Matrix.mulVec_neg] using inside (-x) (norm_neg _))
  rw [Matrix.zero_mulVec]
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

theorem cone_bound [NeZero d] (hc : IsClosed K) (hu : u ∈ interior K)
    (pointed : ∀ x ∈ K, -x ∈ K → x = 0) :
    ∃ c > 0, ∀ P : Mat d, MapsTo P.mulVec K K → ‖P‖ = 1 → c ≤ ‖P.mulVec u‖ := by
  let T := {P : Mat d | ∀ y : K, P.mulVec y.val ∈ K}
  have ht : IsClosed T := by
    unfold T
    rw [ofPred_forall]
    exact isClosed_iInter fun y => hc.preimage
      (continuous_id.matrix_mulVec (continuous_const (y := y.val)))
  let S := Metric.sphere (0 : Mat d) 1 ∩ T
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right ht
  have h1 : (1 : Mat d) ∈ S := by
    refine ⟨by simp,fun y => ?_⟩
    simp
  have cont : Continuous fun P : Mat d => ‖P.mulVec u‖ :=
    (continuous_id.matrix_mulVec continuous_const).norm
  obtain ⟨Q,hQ,bQ⟩ := hS.exists_isMinOn ⟨1,h1⟩ cont.continuousOn
  refine ⟨‖Q.mulVec u‖, norm_pos_iff.mpr ?_, fun P hP nP =>
    bQ (show P ∈ S from ⟨by simpa [Metric.mem_sphere], fun y => hP y.property⟩)⟩
  intro e
  have eq := cone_detect hu pointed (P := Q) (fun y hy => hQ.2 ⟨y,hy⟩) e
  simpa [eq,Metric.mem_sphere] using hQ.1

theorem maps_prod {A : Family m d} (hA : ∀ i x, x ∈ K → (A i).mulVec x ∈ K)
    (w : Word m) : MapsTo (prod A w).mulVec K K := by
  induction w with
  | nil => intro x hx; simpa
  | cons i w ih =>
    intro x hx
    rw [prod_cons,← Matrix.mulVec_mulVec]
    exact ih (hA _ _ hx)

theorem common_cone [NeZero m] [NeZero d] (A : Family m d) (hc : IsClosed K)
    (hi : (interior K).Nonempty) (hs : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    (pointed : ∀ x ∈ K, -x ∈ K → x = 0) (hA : ∀ i x, x ∈ K → (A i).mulVec x ∈ K) :
    F A = L A := by
  apply (F_le_L A).antisymm
  rcases (L_nn A).eq_or_lt with eq|p
  · exact eq.symm.le.trans (F_nn A)
  obtain ⟨u,hu⟩ := hi
  obtain ⟨c,hc',b⟩ := cone_bound hc hu pointed
  apply away (x := u) pi_norm p hc'
  intro w
  let P := prod A w
  have lw : L A ^ w.length ≤ ‖P‖ := by rw [← pi_op]; exact L_pow A pi_norm w
  have hp := (pow_pos p _).trans_le lw
  have map : MapsTo (‖P‖⁻¹ • P).mulVec K K := by
    intro x hx
    rw [Matrix.smul_mulVec]
    exact hs _ (inv_pos.mpr hp).le _ (maps_prod hA w hx)
  have t := b _ map (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
  rw [Matrix.smul_mulVec,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    le_inv_mul_iff₀ hp,mul_comm] at t
  exact (mul_le_mul_of_nonneg_left lw hc'.le).trans t

theorem positive_cone [NeZero m] [NeZero d] (A : Family m d)
    (hA : ∀ i j l, 0 ≤ A i j l) : F A = L A := by
  let K := {x : Vec d | ∀ j, 0 ≤ x j}
  apply common_cone A (K := K)
  · unfold K
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · let U := {x : Vec d | ∀ j, 0 < x j}
    have ho : IsOpen U := by
      unfold U
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
    exact ⟨fun _ => 1, interior_maximal (show U ⊆ K from fun _ hx j => (hx j).le) ho
      (fun _ => zero_lt_one)⟩
  · exact fun _ hc _ hx j => mul_nonneg hc (hx j)
  · intro x hx hm
    exact funext fun j => le_antisymm (neg_nonneg.mp (hm j)) (hx j)
  · intro i x hx j
    change 0 ≤ ∑ l, A i j l * x l
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hA i j l) (hx l)

theorem prove_cone :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (∀ K : Set (Vec d), IsClosed K → Convex ℝ K → (interior K).Nonempty →
      (∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) →
      (∀ x ∈ K, -x ∈ K → x = 0) → (∀ i x, x ∈ K → (A i).mulVec x ∈ K) →
      F A = L A) ∧ ((∀ i j l, 0 ≤ A i j l) → F A = L A) := by
  intro m d hm hd A
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨fun _ hc _ => common_cone A hc,positive_cone A⟩

end FeedbackProof
end
