module

public import FeedbackRates.Proofs.Formulas

/-!
# Invariant sets, rank one limits and positive cones

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d} {N : Vec d → ℝ} {x : Vec d} {r c : ℝ}

section
variable [NeZero m] [NeZero d]

theorem away (h : IsNorm N) (hr : 0 < r) (hc : 0 < c)
    (b : ∀ w : Word m, c * r^w.length ≤ N ((prod A w).mulVec x)) : r ≤ F A := by
  by_contra! lt
  obtain ⟨σ,lim⟩ := (F_decay h hr).mp lt x
  obtain ⟨n,hn⟩ := (Tendsto.eventually_lt_const hc lim).exists
  have bn := b (first σ n)
  rw [length_first] at bn
  exact ((div_lt_iff₀ (pow_pos hr n)).mp hn).not_ge bn

omit [NeZero m] [NeZero d] in
theorem inv_stable {S : Set (Vec d)}
    (hi : ∀ i x, x ∈ S → r⁻¹ • (A i).mulVec x ∈ S)
    (w : Word m) (hx : x ∈ S) :
    (r^w.length)⁻¹ • (prod A w).mulVec x ∈ S := by
  induction w generalizing x with
  | nil => simpa
  | cons i w ih =>
    have e := ih (hi i x hx)
    rw [Matrix.mulVec_smul,smul_smul,Matrix.mulVec_mulVec,← mul_inv,← pow_succ] at e
    rw [prod_cons,List.length_cons]
    exact e

theorem inv_lower (h : IsNorm N) (hr : 0 < r) (S : Set (Vec d)) (hne : S.Nonempty)
    (bd : ∃ c > 0, ∀ x ∈ S, c ≤ N x)
    (hi : ∀ i x, x ∈ S → r⁻¹ • (A i).mulVec x ∈ S) : r ≤ F A := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨c,hc,b⟩ := bd
  apply away (x := x) h hr hc
  intro w
  have t := b _ (inv_stable hi w hx)
  rw [h.smul,abs_of_pos (inv_pos.mpr (pow_pos hr _)),le_inv_mul_iff₀ (pow_pos hr _),mul_comm] at t
  exact t

theorem invariant_set (p : 0 < L A) :
    F A = L A ↔ ∃ S : Set (Vec d), S.Nonempty ∧ IsClosed S ∧
      (∃ c > 0, ∀ x ∈ S, c ≤ eucl x) ∧
      ∀ i x, x ∈ S → (L A)⁻¹ • (A i).mulVec x ∈ S := by
  constructor
  · intro eq
    obtain ⟨x,hx,b⟩ := (le_F_iff eucl_norm p.le).mp eq.ge
    let S := Set.range (fun w => (L A ^ w.length)⁻¹ • (prod A w).mulVec x)
    refine ⟨closure S,(range_nonempty _).mono subset_closure,isClosed_closure,
      ⟨1,zero_lt_one,?_⟩,?_⟩
    · have hs : S ⊆ {x | 1 ≤ eucl x} := by
        rintro _ ⟨w,rfl⟩
        change 1 ≤ eucl _
        by_cases hw : w = []
        · simp [hw,hx]
        rw [eucl_norm.smul,abs_of_pos (inv_pos.mpr (pow_pos p _)),
          le_inv_mul_iff₀ (pow_pos p _),mul_one]
        exact b w hw
      exact fun _ hy => closure_minimal hs (isClosed_le continuous_const eucl_norm.continuous) hy
    · intro i
      have maps : MapsTo (fun y => (L A)⁻¹ • (A i).mulVec y) S S := by
        rintro _ ⟨w,rfl⟩
        refine ⟨w ++ [i],?_⟩
        simp only [prod_act,List.length_append,List.length_singleton,pow_succ,
          prod_cons,prod_nil,Matrix.one_mul,Matrix.mulVec_smul,smul_smul,mul_inv_rev]
      exact fun _ hy => maps.closure
        ((continuous_const (y := (L A)⁻¹)).smul ((continuous_const (y := A i)).matrix_mulVec continuous_id)) hy
  · rintro ⟨S,hs,_,bd,hi⟩
    exact (F_le_L A).antisymm (inv_lower eucl_norm p S hs bd hi)

end

open scoped Matrix.Norms.Operator

theorem rank_one_line (P : Mat d) (hp : P.rank = 1) :
    ∃ u : Vec d, u ≠ 0 ∧ ∀ x, ∃ a : ℝ, P.mulVec x = a • u := by
  unfold Matrix.rank at hp
  obtain ⟨u,hu,b⟩ := finrank_eq_one_iff'.mp hp
  refine ⟨u.val,fun e => hu (Subtype.ext e),fun x => ?_⟩
  obtain ⟨a,ha⟩ := b ⟨P.mulVec x,x,rfl⟩
  exact ⟨a,congrArg Subtype.val ha.symm⟩

theorem rank_one_peak [NeZero d] (P : Mat d) (hp : P.rank = 1) :
    ∃ u : Vec d, ∀ Q : Mat d, ‖Q*P‖ ≤ ‖Q.mulVec u‖ := by
  obtain ⟨v,hv,line⟩ := rank_one_line P hp
  obtain ⟨x,_,hx⟩ := (pi_norm.op_max P).1
  rw [pi_op] at hx
  obtain ⟨a,ha⟩ := line x
  refine ⟨P.mulVec x, fun Q => ?_⟩
  obtain ⟨y,hy,ey⟩ := (pi_norm.op_max (Q*P)).1
  rw [pi_op] at ey
  obtain ⟨c,hc⟩ := line y
  have cc : |c| ≤ |a| := by
    have t := Matrix.linfty_opNorm_mulVec P y
    rw [hy,mul_one,hx,ha,hc,norm_smul,norm_smul] at t
    exact le_of_mul_le_mul_right t (norm_pos_iff.mpr hv)
  rw [ey,← Matrix.mulVec_mulVec,hc,ha,Matrix.mulVec_smul,Matrix.mulVec_smul,norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_right cc (norm_nonneg _)

section
variable [NeZero m] [NeZero d]

theorem limit_product_lower (p : 0 < L A) {P : Mat d}
    (hp : P ∈ closure {M | ∃ w : Word m, M = (L A ^ w.length)⁻¹ • prod A w})
    (v : Word m) : L A ^ v.length ≤ ‖prod A v * P‖ := by
  have hcl : IsClosed {M | L A ^ v.length ≤ ‖prod A v * M‖} :=
    isClosed_le continuous_const (continuous_const.matrix_mul continuous_id).norm
  refine closure_minimal ?_ hcl hp
  rintro _ ⟨w,rfl⟩
  change L A ^ v.length ≤ ‖prod A v * _‖
  rw [Matrix.mul_smul,← prod_append,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos p _)),le_inv_mul_iff₀ (pow_pos p _),← pow_add,
    ← List.length_append,← pi_op]
  exact L_pow A pi_norm _

theorem limit_rank_one (p : 0 < L A) {P : Mat d}
    (hp : P ∈ closure {M | ∃ w : Word m, M = (L A ^ w.length)⁻¹ • prod A w})
    (one : P.rank = 1) : F A = L A := by
  obtain ⟨u,hu⟩ := rank_one_peak P one
  apply (F_le_L A).antisymm
  apply away (x := u) pi_norm p zero_lt_one
  intro w
  rw [one_mul]
  exact (limit_product_lower p hp w).trans (hu _)

theorem rank_one_word (A : Family m d) (w : Word m) (one : (prod A w).rank = 1) :
    F A = L A := by
  rcases (L_nn A).eq_or_lt with e|p
  · exact (F_le_L A).antisymm (e.symm.le.trans (F_nn A))
  apply limit_rank_one (P := (L A ^ w.length)⁻¹ • prod A w) p (subset_closure ⟨w,rfl⟩)
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr
    (inv_ne_zero (pow_pos p _).ne'))]
  exact one
end

theorem prove_invariant :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (0 < L A →
      (F A = L A ↔ ∃ S : Set (Vec d), S.Nonempty ∧ IsClosed S ∧
        (∃ c > 0, ∀ x ∈ S, c ≤ eucl x) ∧
        ∀ i x, x ∈ S → (L A)⁻¹ • (A i).mulVec x ∈ S) ∧
      (∀ P ∈ closure {M | ∃ w : Word m, M = (L A ^ w.length)⁻¹ • prod A w},
        Matrix.rank P = 1 → F A = L A)) ∧
    ((∃ w : Word m, w ≠ [] ∧ Matrix.rank (prod A w) = 1) → F A = L A) ∧
    ((∃ w : Word m, w ≠ [] ∧ prod A w = 0) → F A = 0 ∧ L A = 0) := by
  intro m d hm hd A
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun p => ⟨invariant_set p,fun _ hp => limit_rank_one p hp⟩,?_,zero_word⟩
  rintro ⟨w,_,one⟩
  exact rank_one_word A w one

end FeedbackProof
end
