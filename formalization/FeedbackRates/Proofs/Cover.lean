module

public import FeedbackRates.Proofs.Signals

/-!
# Strict cover tests and the common missed direction

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {N : Vec d → ℝ} {A : Family m d} {x : Vec d} {r s : ℝ}

def contracts (A : Family m d) (N : Vec d → ℝ) (r : ℝ) :=
  ∀ x, N x = 1 → ∃ w : Word m, w ≠ [] ∧ N ((prod A w).mulVec x) < r^w.length

theorem ne_first (σ : ℕ → Fin m) {n : ℕ} (hn : 0 < n) : first σ n ≠ [] :=
  List.length_pos_iff.mp (by simpa)

theorem cover_small [NeZero d] (h : IsNorm N) (hr : 0 < r) (t : contracts A N r) :
    ∃ s ∈ Ioo 0 r, ∃ k ≥ 1, covers A N s k := by
  let I := {p : Word m × ℝ // p.1 ≠ [] ∧ p.2 ∈ Ioo 0 r}
  let U (i : I) := {x | N ((prod A i.val.1).mulVec x) < i.val.2 ^ i.val.1.length}
  have ho (i) : IsOpen (U i) :=
    isOpen_lt (h.continuous.comp (continuous_const.matrix_mulVec continuous_id)) continuous_const
  have hs : {x | N x = 1} ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨w,hw,bw⟩ := t x hx
    have ln := List.length_pos_iff.mpr hw
    obtain ⟨s,h₁,h₂⟩ := exists_between ((root_lt (h.nn _) hr.le ln).2 bw)
    have hp := (root_nn (h.nn _) _).trans_lt h₁
    exact mem_iUnion.mpr ⟨⟨(w,s),hw,hp,h₂⟩, (root_lt (h.nn _) hp.le ln).1 h₁⟩
  obtain ⟨f,bf⟩ := h.sphere_compact.elim_finite_subcover U ho hs
  obtain ⟨x,hx⟩ := h.sphere_ne
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (bf hx)
  obtain ⟨a,_,ba⟩ := f.exists_max_image (fun i => i.val.2) ⟨i,hi⟩
  refine ⟨a.val.2,a.property.2, f.sup (fun i => i.val.1.length) + 1, by omega, ?_⟩
  intro y hy
  obtain ⟨j,hj,bj⟩ := mem_iUnion₂.mp (bf hy)
  refine ⟨j.val.1,j.property.1,?_, ?_⟩
  · exact (Finset.le_sup (f := fun i : I => i.val.1.length) hj).trans (Nat.le_succ _)
  · exact lt_of_lt_of_le bj (pow_le_pow_left₀ j.property.2.1.le (ba j hj) _)

theorem contracts_iff_finite (h : IsNorm N) :
    contracts A N r ↔ ∃ W : Finset (Word m), (∀ w ∈ W, w ≠ []) ∧
      ∀ x, N x = 1 → ∃ w ∈ W, N ((prod A w).mulVec x) < r^w.length := by
  constructor
  · intro t
    let U (i : {w : Word m // w ≠ []}) := {x | N ((prod A i.val).mulVec x) < r ^ i.val.length}
    have ho (i) : IsOpen (U i) :=
      isOpen_lt (h.continuous.comp (continuous_const.matrix_mulVec continuous_id)) continuous_const
    have hs : {x | N x = 1} ⊆ ⋃ i, U i := by
      intro x hx
      obtain ⟨w,hw,bw⟩ := t x hx
      exact mem_iUnion.mpr ⟨⟨w,hw⟩,bw⟩
    obtain ⟨f,hf⟩ := h.sphere_compact.elim_finite_subcover U ho hs
    refine ⟨f.image Subtype.val,?_,?_⟩
    · intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact i.property
    · intro x hx
      obtain ⟨i,hi,b⟩ := mem_iUnion₂.mp (hf hx)
      exact ⟨_,Finset.mem_image_of_mem _ hi,b⟩
  · rintro ⟨W,ne,cov⟩ x hx
    obtain ⟨w,hw,bw⟩ := cov x hx
    exact ⟨w,ne w hw,bw⟩

theorem no_contraction :
    ¬ contracts A N r ↔ ∃ x, missed A N r x := by
  unfold contracts missed
  push Not
  rfl

theorem decay_contract {σ : ℕ → Fin m} (hr : 0 < r) (b : decays A N r σ x) :
    ∃ w : Word m, w ≠ [] ∧ N ((prod A w).mulVec x) < r^w.length := by
  obtain ⟨n,bn,hn⟩ := ((Tendsto.eventually_lt_const zero_lt_one b).and
    (eventually_gt_atTop 0)).exists
  exact ⟨first σ n,ne_first σ hn, by rw [length_first]; exact (div_lt_one (by positivity)).mp bn⟩

section
variable [NeZero d] [NeZero m]

theorem F_contract (h : IsNorm N) (b : F A < r) : contracts A N r := by
  intro x hx
  obtain ⟨s,⟨hs,σ,C,_,bd⟩,lt⟩ := point_below h b (h.unit_ne hx)
  exact decay_contract (hs.trans lt) (bounded_decay h hs.le lt bd)

theorem uniform_of_contract (h : IsNorm N) (hr : 0 < r) (t : contracts A N r) :
    ∃ s ∈ Ioo 0 r, ∃ C > 0, ∀ x, ∃ σ, boundedAt A N s C σ x := by
  obtain ⟨s,hs,k,_,cov⟩ := cover_small h hr t
  exact ⟨s,hs,block_point A h hs.1 cov⟩

theorem uniform_below (h : IsNorm N) (b : F A < r) :
    ∃ s ∈ Ioo 0 r, ∃ C > 0, ∀ x, ∃ σ, boundedAt A N s C σ x :=
  uniform_of_contract h ((F_nn A).trans_lt b) (F_contract h b)

theorem F_iff (h : IsNorm N) (hr : 0 < r) : F A < r ↔ contracts A N r := by
  refine ⟨F_contract h,fun t => ?_⟩
  obtain ⟨s,hs,C,hC,b⟩ := uniform_of_contract h hr t
  refine lt_of_le_of_lt (F_le h hs.1 ?_) hs.2
  intro x
  obtain ⟨σ,bσ⟩ := b x
  exact ⟨σ,C,hC,bσ⟩

theorem le_F_iff (h : IsNorm N) (hr : 0 ≤ r) :
    r ≤ F A ↔ ∃ x, missed A N r x := by
  rcases hr.eq_or_lt with e|hp
  · subst r
    obtain ⟨x,hx⟩ := h.sphere_ne
    refine iff_of_true (F_nn A) ⟨x,hx,fun w hw => ?_⟩
    rw [zero_pow (List.length_pos_iff.mpr hw).ne']
    exact h.nn _
  · rw [← no_contraction,← F_iff h hp, not_lt]

theorem L_iff (h : IsNorm N) (hr : 0 < r) :
    L A < r ↔ ∃ w : Word m, w ≠ [] ∧ op N (prod A w) < r^w.length := by
  constructor
  · intro b
    obtain ⟨s,⟨hs,σ,C,_,bd⟩,lt⟩ := common_below h b
    obtain ⟨n,bn,hn⟩ := ((geometric_lt hs.le lt C).and (eventually_gt_atTop 0)).exists
    exact ⟨first σ n,ne_first σ hn,by
      rw [length_first]
      exact lt_of_le_of_lt (h.op_le _ fun x => bd x n) bn⟩
  · rintro ⟨w,hw,bw⟩
    have ln := List.length_pos_iff.mpr hw
    obtain ⟨s,h₁,h₂⟩ := exists_between ((root_lt (h.op_nn _) hr.le ln).2 bw)
    have hp := (root_nn (h.op_nn _) _).trans_lt h₁
    exact lt_of_le_of_lt ((L_glb A h).1
      (block_common h hp hw ((root_lt (h.op_nn _) hp.le ln).1 h₁).le)) h₂

theorem L_pow (A : Family m d) (h : IsNorm N) (w : Word m) :
    L A ^ w.length ≤ op N (prod A w) := by
  by_cases e : w = []
  · simp [e,h.op_one]
  rcases (L_nn A).eq_or_lt with z|p
  · rw [← z,zero_pow (List.length_pos_iff.mpr e).ne']
    exact h.op_nn _
  exact le_of_not_gt fun b => (lt_irrefl _ ((L_iff h p).mpr ⟨w,e,b⟩))

theorem zero_word (hw : ∃ w : Word m, w ≠ [] ∧ prod A w = 0) : F A = 0 ∧ L A = 0 := by
  obtain ⟨w,hw,b⟩ := hw
  have e : L A = 0 := by
    by_contra he
    have hp := (L_nn A).lt_of_ne (Ne.symm he)
    have bl := L_pow A eucl_norm w
    rw [b,eucl_norm.op_zero] at bl
    exact (pow_pos hp _).not_ge bl
  exact ⟨le_antisymm ((F_le_L A).trans e.le) (F_nn A), e⟩

theorem L_decay (h : IsNorm N) (hr : 0 < r) :
    L A < r ↔ ∃ σ, ∀ x, decays A N r σ x := by
  constructor
  · intro b
    obtain ⟨s,⟨hs,σ,C,_,bd⟩,lt⟩ := common_below h b
    exact ⟨σ,fun x => bounded_decay h hs.le lt (bd x)⟩
  · rintro ⟨σ,bσ⟩
    obtain ⟨K,hK,bK⟩ := columns h
    let f (i : Fin d) (n : ℕ) := N ((prod A (first σ n)).mulVec (axis i)) / r^n
    have ct : Tendsto (fun n => K * ∑ i, f i n) atTop (𝓝 0) := by
      have lim (i : Fin d) (_ : i ∈ Finset.univ) : Tendsto (f i) atTop (𝓝 0) := bσ _
      simpa using (tendsto_finsetSum Finset.univ lim).const_mul K
    obtain ⟨n,bn,hn⟩ := ((ct.eventually_lt_const zero_lt_one).and (eventually_gt_atTop 0)).exists
    apply (L_iff h hr).mpr
    refine ⟨first σ n,ne_first σ hn,?_⟩
    rw [length_first]
    unfold f at bn
    rw [← Finset.sum_div,← mul_div_assoc,div_lt_one (pow_pos hr _)] at bn
    exact (bK _).trans_lt bn

theorem F_decay (h : IsNorm N) (hr : 0 < r) :
    F A < r ↔ ∀ x, ∃ σ, decays A N r σ x := by
  constructor
  · intro b x
    obtain ⟨s,hs,C,_,bs⟩ := uniform_below h b
    obtain ⟨σ,bσ⟩ := bs x
    exact ⟨σ,bounded_decay h hs.1.le hs.2 bσ⟩
  · intro b
    apply (F_iff h hr).mpr
    intro x _
    obtain ⟨σ,bσ⟩ := b x
    exact decay_contract hr bσ

end

theorem prove_finiteCover :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    ∀ r : ℝ, 0 < r →
      (F A < r ↔ ∀ x, N x = 1 → ∃ w : Word m, w ≠ [] ∧
        N ((prod A w).mulVec x) < r ^ w.length) ∧
      (F A < r ↔ ∃ W : Finset (Word m), (∀ w ∈ W, w ≠ []) ∧
        ∀ x, N x = 1 → ∃ w ∈ W, N ((prod A w).mulVec x) < r ^ w.length) ∧
      (F A < r ↔ ∃ n ≥ 1, covers A N r n) ∧
      (F A < r → ∃ s ∈ Ioo 0 r, ∃ C > 0, ∀ x, ∃ σ, boundedAt A N s C σ x) := by
  intro m d hm hd A N h r hr
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨F_iff h hr, (F_iff h hr).trans (contracts_iff_finite h),?_,uniform_below h⟩
  constructor
  · intro b
    obtain ⟨s,hs,k,hk,cov⟩ := cover_small h hr (F_contract h b)
    refine ⟨k,hk,fun x hx => ?_⟩
    obtain ⟨w,hw,kw,bw⟩ := cov x hx
    exact ⟨w,hw,kw,bw.trans_le (pow_le_pow_left₀ hs.1.le hs.2.le _)⟩
  · rintro ⟨n,_,cov⟩
    apply (F_iff h hr).mpr
    intro x hx
    obtain ⟨w,hw,_,bw⟩ := cov x hx
    exact ⟨w,hw,bw⟩

theorem prove_equalityWitness :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (F A = L A ↔ ∃ x, missed A N (L A) x) ∧
    (L A = 0 → F A = 0 ∧ ∀ x, N x = 1 → missed A N (L A) x) := by
  intro m d hm hd A N h
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨⟨fun e => (le_F_iff h (L_nn A)).mp e.ge,
    fun b => (F_le_L A).antisymm ((le_F_iff h (L_nn A)).mpr b)⟩, ?_⟩
  intro e
  refine ⟨le_antisymm ((F_le_L A).trans e.le) (F_nn A),fun x hx => ⟨hx,fun w hw => ?_⟩⟩
  rw [e,zero_pow (List.length_pos_iff.mpr hw).ne']
  exact h.nn _

theorem prove_scaledConvergence :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    ∀ r : ℝ, 0 < r → (F A < r ↔ ∀ x, ∃ σ, decays A N r σ x) ∧
      (L A < r ↔ ∃ σ, ∀ x, decays A N r σ x) := by
  intro m d hm hd A N h r hr
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨F_decay h hr,L_decay h hr⟩

end FeedbackProof
end
