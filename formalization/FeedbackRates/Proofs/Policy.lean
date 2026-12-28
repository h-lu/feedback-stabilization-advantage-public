module

public import FeedbackRates.Proofs.Cover

/-!
# Borel homogeneous feedback from the least feasible peak bound

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d} {N : Vec d → ℝ} {r : ℝ}

/-- Feasible bounds on the peak of the discounted trajectory, including time zero. -/
def peaks (A : Family m d) (N : Vec d → ℝ) (r : ℝ) (x : Vec d) : Set ℝ :=
  {b | ∃ σ, ∀ n, N ((prod A (first σ n)).mulVec x) ≤ b * r^n}

def peak (A : Family m d) (N : Vec d → ℝ) (r : ℝ) (x : Vec d) :=
  sInf (peaks A N r x)

theorem peaks_closed (A : Family m d) (h : IsNorm N) (r : ℝ) :
    IsClosed {p : Vec d × ℝ | p.2 ∈ peaks A N r p.1} := by
  let S := {z : (Vec d × ℝ) × (ℕ → Fin m) |
    ∀ n, N ((prod A (first z.2 n)).mulVec z.1.1) ≤ z.1.2 * r^n}
  have hs : IsClosed S := by
    unfold S
    rw [ofPred_forall]
    refine isClosed_iInter fun n => isClosed_le ?_ (continuous_fst.snd.mul continuous_const)
    exact h.continuous.comp (((continuous_first (prod A) n).comp continuous_snd).matrix_mulVec
      continuous_fst.fst)
  have he : {p : Vec d × ℝ | p.2 ∈ peaks A N r p.1} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨σ,b⟩
      exact ⟨(p,σ),b,rfl⟩
    · rintro ⟨⟨q,σ⟩,b,rfl⟩
      exact ⟨σ,b⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

theorem peaks_lb (A : Family m d) (N : Vec d → ℝ) (r : ℝ) (x : Vec d) :
    N x ∈ lowerBounds (peaks A N r x) := by
  rintro b ⟨σ,h⟩
  simpa using h 0

theorem peaks_smul (h : IsNorm N) {b : ℝ} {x : Vec d} (e : b ∈ peaks A N r x) (c : ℝ) :
    |c| * b ∈ peaks A N r (c • x) := by
  obtain ⟨σ,bσ⟩ := e
  refine ⟨σ,fun n => ?_⟩
  rw [Matrix.mulVec_smul,h.smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bσ n) (abs_nonneg c)

section
variable [NeZero m] [NeZero d]

theorem peaks_uniform (h : IsNorm N) (b : F A < r) :
    ∃ C > 0, ∀ x, C * N x ∈ peaks A N r x := by
  obtain ⟨s,hs,C,hC,bd⟩ := uniform_below h b
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨σ,bσ⟩ := bd x
  refine ⟨σ,fun n => (bσ n).trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le _) (mul_nonneg hC.le (h.nn _))

theorem peak_least (h : IsNorm N) (b : F A < r) (x) :
    IsLeast (peaks A N r x) (peak A N r x) := by
  obtain ⟨C,_,bC⟩ := peaks_uniform h b
  have closed : IsClosed (peaks A N r x) :=
    (peaks_closed A h r).preimage
      (show Continuous fun t : ℝ => (x,t) from continuous_const.prodMk continuous_id)
  exact closed.isLeast_csInf ⟨_,bC x⟩ ⟨_,peaks_lb A N r x⟩

theorem peak_smul (h : IsNorm N) (b : F A < r) {c : ℝ} (hc : c ≠ 0) (x) :
    peak A N r (c • x) = |c| * peak A N r x := by
  apply le_antisymm ((peak_least h b _).2 (peaks_smul h (peak_least h b x).1 c))
  have t := peaks_smul h (peak_least h b (c • x)).1 c⁻¹
  rw [abs_inv,inv_smul_smul₀ hc] at t
  exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp ((peak_least h b _).2 t)

theorem peak_measurable (h : IsNorm N) (b : F A < r) : Measurable (peak A N r) := by
  apply measurable_of_Iic
  intro t
  have e : (peak A N r) ⁻¹' Iic t = {x | t ∈ peaks A N r x} := by
    ext x
    change peak A N r x ≤ t ↔ _
    refine ⟨fun ht => ?_,fun hx => (peak_least h b x).2 hx⟩
    obtain ⟨σ,bσ⟩ := (peak_least h b x).1
    exact ⟨σ,fun n => (bσ n).trans
      (mul_le_mul_of_nonneg_right ht (pow_nonneg ((F_nn A).trans b.le) _))⟩
  rw [e]
  exact ((peaks_closed A h r).preimage
    (show Continuous fun x : Vec d => (x,t) from continuous_id.prodMk continuous_const)).measurableSet

theorem peak_step (h : IsNorm N) (b : F A < r) (x) :
    ∃ i, peak A N r ((A i).mulVec x) ≤ r * peak A N r x := by
  obtain ⟨σ,bσ⟩ := (peak_least h b x).1
  refine ⟨σ 0,(peak_least h b _).2 ⟨fun j => σ (1+j),fun n => ?_⟩⟩
  have e := bσ (n+1)
  rw [first_cons, prod_cons,← Matrix.mulVec_mulVec, pow_succ',← mul_assoc,mul_comm _ r] at e
  exact e

omit [NeZero m] [NeZero d] in
theorem homogeneous_selector {p : Vec d → Fin m → Prop}
    (hm : ∀ i, MeasurableSet {x | p x i}) (hne : ∀ x, ∃ i, p x i)
    (hh : ∀ c : ℝ, c ≠ 0 → ∀ x i, p (c • x) i ↔ p x i) :
    ∃ π : Vec d → Fin m, Measurable π ∧
      (∀ c : ℝ, c ≠ 0 → ∀ x, x ≠ 0 → π (c • x) = π x) ∧ ∀ x, p x (π x) := by
  classical
  let S (x) := Finset.univ.filter (p x)
  have mem (x i) : i ∈ S x ↔ p x i := by simp [S]
  have ne (x) : (S x).Nonempty := (hne x).imp fun i => (mem x i).mpr
  let π (x) := (S x).min' (ne x)
  have good (x) := (mem x (π x)).mp (Finset.min'_mem _ _)
  have least (x i) (hi : p x i) : π x ≤ i := Finset.min'_le _ _ ((mem _ _).mpr hi)
  refine ⟨π,?_,?_,good⟩
  · apply measurable_to_countable
    intro y
    have e : π ⁻¹' {π y} = {x | p x (π y)} ∩ ⋂ i : {i // i < π y}, {x | p x i.val}ᶜ := by
      ext x
      change π x = π y ↔ _
      constructor
      · intro eq
        refine ⟨eq ▸ good x,mem_iInter.mpr fun i hi => ?_⟩
        exact (least x _ hi).not_gt (eq.symm ▸ i.property)
      · rintro ⟨hy,hx⟩
        exact le_antisymm (least x _ hy) (le_of_not_gt fun lt =>
          (mem_iInter.mp hx ⟨π x,lt⟩) (good x))
    rw [e]
    exact (hm _).inter (MeasurableSet.iInter fun i => (hm _).compl)
  · intro c hc x _
    exact le_antisymm (least _ _ ((hh c hc _ _).mpr (good x)))
      (least _ _ ((hh c hc _ _).mp (good _)))

theorem F_upper : UpperSemicontinuous (F (m := m) (d := d)) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  rw [isOpen_iff_forall_mem_open]
  intro A b
  change F A < r at b
  let S := {x : Vec d | eucl x = 1}
  let V (w : {w : Word m // w ≠ []}) :=
    {z : Family m d × Vec d | eucl ((prod z.1 w.val).mulVec z.2) < r^w.val.length}
  have ho : IsOpen (⋃ w, V w) := isOpen_iUnion fun w =>
    isOpen_lt (continuous_eval eucl_norm _) continuous_const
  have sub : ({A} : Set (Family m d)) ×ˢ S ⊆ ⋃ w, V w := by
    rintro ⟨B,x⟩ ⟨e,hx⟩
    change B = A at e
    subst B
    obtain ⟨w,hw,bw⟩ := F_contract eucl_norm b x hx
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,bw⟩
  obtain ⟨U,T,hU,_,hA,hT,hUT⟩ := generalized_tube_lemma isCompact_singleton
    eucl_norm.sphere_compact ho sub
  refine ⟨U,?_,hU,hA rfl⟩
  intro B hB
  apply (F_iff eucl_norm ((F_nn A).trans_lt b)).mpr
  intro x hx
  obtain ⟨w,bw⟩ := mem_iUnion.mp (hUT (show (B,x) ∈ U ×ˢ T from ⟨hB,hT hx⟩))
  exact ⟨w.val,w.property,bw⟩

end

theorem prove_stationary :
  ∀ (m d : ℕ), 0 < m → 0 < d → UpperSemicontinuous (F (m := m) (d := d)) ∧
    ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N → ∀ r > F A,
      ∃ π : Vec d → Fin m, Measurable π ∧
        (∀ (c : ℝ), c ≠ 0 → ∀ x, x ≠ 0 → π (c • x) = π x) ∧
        ∃ C > 0, ∀ x n, N (closedLoop A π x n) ≤ C * r ^ n * N x := by
  intro m d hm hd
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨F_upper,?_⟩
  intro A N h r b
  let p := fun x i => peak A N r ((A i).mulVec x) ≤ r * peak A N r x
  have hm' (i) : MeasurableSet {x | p x i} := by
    have hV := peak_measurable h b
    exact measurableSet_le (hV.comp (continuous_const.matrix_mulVec continuous_id).measurable)
      (hV.const_mul r)
  have hh (c : ℝ) (hc : c ≠ 0) (x i) : p (c • x) i ↔ p x i := by
    unfold p
    rw [Matrix.mulVec_smul,peak_smul h b hc,peak_smul h b hc,
      mul_left_comm r, mul_le_mul_iff_right₀ (abs_pos.mpr hc)]
  obtain ⟨π,hπ,hom,step⟩ := homogeneous_selector hm' (peak_step h b) hh
  obtain ⟨C,hC,bC⟩ := peaks_uniform h b
  refine ⟨π,hπ,hom,C,hC,fun x n => ?_⟩
  have hp := (F_nn A).trans_lt b
  apply (peaks_lb _ _ _ _ (peak_least h b _).1).trans
  induction n with
  | zero =>
    simpa [closedLoop] using (peak_least h b x).2 (bC x)
  | succ n ih =>
    rw [closedLoop,Function.iterate_succ_apply']
    apply (step _).trans
    apply (mul_le_mul_of_nonneg_left ih hp.le).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

end FeedbackProof
end
