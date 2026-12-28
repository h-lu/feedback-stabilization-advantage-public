module

public import FeedbackRates.Proofs.Cover

/-!
# Rate comparison, conjugacy and relabelling

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {N : Vec d → ℝ} {M : Vec k → ℝ} {A : Family m d} {r s : ℝ}

theorem prod_scaled (A : Family m d) (f : Fin m → ℝ) (w : Word m) :
    prod (fun i => f i • A i) w = (w.map f).prod • prod A w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm,
      List.map_cons,List.prod_cons,prod_cons]

theorem prod_scale (A : Family m d) (c : Fin m → ℝ) (w : Word m) :
    prod (scale A c) w = Real.exp (cost c w) • prod A w := by
  unfold scale
  rw [prod_scaled]
  congr 1
  unfold cost
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,Real.exp_add,ih]

theorem prod_smul (A : Family m d) (s : ℝ) (w : Word m) :
    prod (s • A) w = s^w.length • prod A w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [prod_cons, ih, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      List.length_cons,pow_succ,prod_cons]

theorem prod_intertwine {e : ℕ} {B : Family m e} {P : Matrix (Fin e) (Fin d) ℝ}
    (g : ∀ i, P * A i = B i * P) (w : Word m) :
    P * prod A w = prod B w * P := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [prod_cons,← Matrix.mul_assoc,ih,Matrix.mul_assoc,g,← Matrix.mul_assoc,prod_cons]

theorem prod_map {l : ℕ} (B : Family l d) (f : Fin m → Fin l) (w : Word m) :
    prod B (w.map f) = prod (B ∘ f) w := by simp [prod,List.map_map]

theorem prod_range {l : ℕ} {B : Family l d} (h : Set.range A ⊆ Set.range B) (w : Word m) :
    ∃ v : Word l, v.length = w.length ∧ prod B v = prod A w := by
  have b (i) := h (Set.mem_range_self i)
  choose f hf using b
  exact ⟨w.map f,List.length_map _, by rw [prod_map,show B ∘ f = A from funext hf]⟩

theorem pull_norm (h : IsNorm M) {P : Matrix (Fin k) (Fin d) ℝ}
    (e : Function.Injective P.mulVec) : IsNorm (fun x => M (P.mulVec x)) := by
  refine ⟨fun x => h.nn _,fun x => ?_,fun c x => ?_,fun x y => ?_⟩
  · simp only [h.eq_zero]
    exact ⟨fun eq => e (by rw [eq,Matrix.mulVec_zero]), by rintro rfl; simp⟩
  · simp only [Matrix.mulVec_smul,h.smul]
  · simp only [Matrix.mulVec_add]
    exact h.add _ _

/-- Transfer upper bounds word by word. A unit vector on the new system can
be lifted to a unit vector for the old norm independently of the chosen word. -/
theorem transfer_words [NeZero m] [NeZero d] [NeZero k] {l : ℕ} [NeZero l]
    {B : Family l k} (h : IsNorm N) (g : IsNorm M) (hs : 0 < s)
    (matchWord : ∃ f : Vec k → Vec d, (∀ x, M x = 1 → N (f x) = 1) ∧
      ∀ w : Word m, ∃ v : Word l, v.length = w.length ∧
        ∀ x, M ((prod B v).mulVec x) ≤ s^w.length * N ((prod A w).mulVec (f x))) :
    F B ≤ s * F A ∧ L B ≤ s * L A := by
  obtain ⟨f,hf,b⟩ := matchWord
  constructor
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hp := (mul_nonneg hs.le (F_nn A)).trans_lt hr
    apply le_of_lt
    apply (F_iff g hp).mpr
    intro x hx
    have ha : F A < r/s := (lt_div_iff₀ hs).mpr (by rwa [mul_comm])
    obtain ⟨w,hw,bw⟩ := F_contract h ha _ (hf x hx)
    obtain ⟨v,hv,bv⟩ := b w
    refine ⟨v,List.length_pos_iff.mp (hv.symm ▸ List.length_pos_iff.mpr hw),?_⟩
    rw [hv]
    apply lt_of_le_of_lt (bv x)
    rwa [div_pow,lt_div_iff₀ (pow_pos hs _),mul_comm] at bw
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hp := (mul_nonneg hs.le (L_nn A)).trans_lt hr
    have ha : L A < r/s := (lt_div_iff₀ hs).mpr (by rwa [mul_comm])
    obtain ⟨w,hw,bw⟩ := (L_iff h (div_pos hp hs)).mp ha
    obtain ⟨v,hv,bv⟩ := b w
    apply le_of_lt
    apply (L_iff g hp).mpr
    refine ⟨v,List.length_pos_iff.mp (hv.symm ▸ List.length_pos_iff.mpr hw),?_⟩
    obtain ⟨x,hx,ex⟩ := (g.op_max (prod B v)).1
    rw [ex,hv]
    apply lt_of_le_of_lt (bv x)
    rw [div_pow,lt_div_iff₀ (pow_pos hs _),mul_comm] at bw
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((h.op_max _).2 ⟨_,hf _ hx,rfl⟩)
      (pow_nonneg hs.le _)) bw

theorem factor_bound [NeZero m] [NeZero d] {B : Family m d} (hs : 0 < s)
    (b : ∀ i, ∃ a : ℝ, |a| ≤ s ∧ B i = a • A i) :
    F B ≤ s * F A ∧ L B ≤ s * L A := by
  choose a ha ea using b
  have bound (w : Word m) : |(w.map a).prod| ≤ s^w.length := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons,List.prod_cons,abs_mul,List.length_cons,pow_succ']
      exact mul_le_mul (ha i) ih (abs_nonneg _) hs.le
  refine transfer_words eucl_norm eucl_norm hs ⟨id,fun _ e => e,fun w => ⟨w,rfl,?_⟩⟩
  intro x
  rw [show B = fun i => a i • A i from funext ea,prod_scaled,Matrix.smul_mulVec,eucl_norm.smul]
  exact mul_le_mul_of_nonneg_right (bound w) (eucl_norm.nn _)

theorem common_scale [NeZero m] [NeZero d] (A : Family m d) (hs : 0 < s) :
    F (s • A) = s * F A ∧ L (s • A) = s * L A := by
  have fwd := factor_bound (A := A) (B := s • A) hs fun _ =>
    ⟨s,(abs_of_pos hs).le,rfl⟩
  have rev := factor_bound (A := s • A) (B := A) (inv_pos.mpr hs) fun i =>
    ⟨s⁻¹,(abs_of_pos (inv_pos.mpr hs)).le,by rw [Pi.smul_apply,inv_smul_smul₀ hs.ne']⟩
  exact ⟨fwd.1.antisymm ((le_inv_mul_iff₀ hs).mp rev.1),
    fwd.2.antisymm ((le_inv_mul_iff₀ hs).mp rev.2)⟩

theorem range_bound [NeZero m] [NeZero d] [NeZero k] {B : Family k d}
    (h : Set.range A ⊆ Set.range B) : F B ≤ F A ∧ L B ≤ L A := by
  have e : F B ≤ 1 * F A ∧ L B ≤ 1 * L A := by
    apply transfer_words eucl_norm eucl_norm zero_lt_one
    refine ⟨id,fun _ e => e,fun w => ?_⟩
    obtain ⟨v,hv,ev⟩ := prod_range h w
    exact ⟨v,hv,by simp [ev]⟩
  simpa using e

theorem similar_bound [NeZero m] [NeZero d] {B : Family m d} {P : Mat d} (hp : P.det ≠ 0)
    (e : ∀ i, P * A i = B i * P) : F A ≤ F B ∧ L A ≤ L B := by
  have hi := Matrix.mulVec_injective_of_isUnit
    ((P.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hp))
  have b : F A ≤ 1 * F B ∧ L A ≤ 1 * L B := by
    apply transfer_words eucl_norm (pull_norm eucl_norm hi) zero_lt_one
    refine ⟨P.mulVec,fun _ eq => eq,fun w => ⟨w,rfl,fun x => ?_⟩⟩
    simp only [Matrix.mulVec_mulVec,prod_intertwine e,one_pow,one_mul,le_refl]
  simpa using b

theorem similar [NeZero m] [NeZero d] {B : Family m d} {P : Mat d} (hp : P.det ≠ 0)
    (e : ∀ i, P * A i = B i * P) : F A = F B ∧ L A = L B := by
  have hp' : IsUnit P.det := isUnit_iff_ne_zero.mpr hp
  have rev (i) : P⁻¹ * B i = A i * P⁻¹ := by
    calc
      _ = P⁻¹ * (B i * P) * P⁻¹ := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,P.mul_nonsing_inv hp',Matrix.mul_one]
      _ = _ := by rw [← e,← Matrix.mul_assoc,P.nonsing_inv_mul hp',Matrix.one_mul]
  have f := similar_bound hp e
  have g := similar_bound (by simpa [Matrix.det_nonsing_inv] using hp) rev
  exact ⟨f.1.antisymm g.1,f.2.antisymm g.2⟩

theorem prove_commonScale :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (∀ s : ℝ, 0 < s → F (s • A) = s * F A ∧ L (s • A) = s * L A) ∧
    (F A < L A ↔ ∃ r > 0, (∀ x, ∃ σ, decays A N r σ x) ∧
      ¬ ∃ σ, ∀ x, decays A N r σ x) := by
  intro m d hm hd A N h
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun s hs => common_scale A hs, ?_⟩
  constructor
  · intro lt
    have hp := (F_nn A).trans_lt lt
    exact ⟨_,hp,(F_decay h hp).mp lt,fun e => (lt_irrefl _ ((L_decay h hp).mpr e))⟩
  · rintro ⟨r,hr,b,c⟩
    exact ((F_decay h hr).mpr b).trans_le (le_of_not_gt (mt (L_decay h hr).mp c))

theorem prove_coordinates :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    (∀ (B : Family m d) (P : Mat d), P.det ≠ 0 → (∀ i, P * A i = B i * P) →
      F A = F B ∧ L A = L B) ∧
    (∀ s : Fin m → ℝ, (∀ i, |s i| = 1) → F (fun i => s i • A i) = F A ∧
      L (fun i => s i • A i) = L A) ∧
    (∀ (k : ℕ) (B : Family k d), Set.range A = Set.range B → F A = F B ∧ L A = L B) := by
  intro m d hm hd A
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun _ _ hp e => similar hp e,?_,?_⟩
  · intro f hf
    let B := fun i => f i • A i
    have a := factor_bound (A := A) (B := B) zero_lt_one fun i => ⟨f i,(hf i).le,rfl⟩
    have b := factor_bound (A := B) (B := A) zero_lt_one fun i =>
      ⟨(f i)⁻¹, by simp [hf],by
        have hi : f i ≠ 0 := abs_pos.mp (by rw [hf]; exact zero_lt_one)
        exact (inv_smul_smul₀ hi (A i)).symm⟩
    simp only [one_mul] at a b
    exact ⟨a.1.antisymm b.1,a.2.antisymm b.2⟩
  · intro k B e
    obtain ⟨i,_⟩ := (show A 0 ∈ Set.range B by rw [← e]; exact mem_range_self _)
    let : NeZero k := ⟨(Nat.zero_le i.val |>.trans_lt i.isLt).ne'⟩
    have a := range_bound e.subset
    have b := range_bound e.symm.subset
    exact ⟨b.1.antisymm a.1,b.2.antisymm a.2⟩

end FeedbackProof
end
