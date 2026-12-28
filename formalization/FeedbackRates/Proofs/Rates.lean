module

public import FeedbackRates.Proofs.Words

/-!
# Signals, bounds in a basis and independence of the norm

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {N M : Vec d → ℝ} {A : Family m d} {x : Vec d} {σ : ℕ → Fin m}
  {r s C : ℝ}

theorem op_prod_le [NeZero d] (A : Family m d) (h : IsNorm N) (hr : 0 ≤ r)
    (b : ∀ i, op N (A i) ≤ r) (w : Word m) : op N (prod A w) ≤ r ^ w.length := by
  induction w with
  | nil => simp [h.op_one]
  | cons i w ih =>
    rw [prod_cons, List.length_cons, pow_succ]
    exact (h.op_mul _ _).trans (mul_le_mul ih (b i) (h.op_nn _) (pow_nonneg hr _))

theorem global_bound [NeZero d] (A : Family m d) (h : IsNorm N) :
    ∃ R ≥ (1 : ℝ), ∀ w, op N (prod A w) ≤ R ^ w.length := by
  obtain ⟨a,ha⟩ := (finite_range fun i => op N (A i)).bddAbove
  exact ⟨max 1 a, le_max_left _ _, op_prod_le A h (le_max_of_le_left zero_le_one)
    fun i => le_max_of_le_right (ha ⟨i,rfl⟩)⟩

theorem transfer [NeZero d] (A : Family m d) (h : IsNorm N) (g : IsNorm M) (hr : 0 < r)
    (hc : 0 < C) :
    ∃ D > 0, ∀ σ x, boundedAt A N r C σ x → boundedAt A M r D σ x := by
  obtain ⟨a,ha,ba⟩ := h.dominates g
  obtain ⟨b,hb,bb⟩ := g.dominates h
  refine ⟨a*C*b, by positivity, ?_⟩
  intro σ x hx n
  calc
    _ ≤ a * _ := ba _
    _ ≤ a * (C * r^n * N x) := mul_le_mul_of_nonneg_left (hx n) ha.le
    _ ≤ a * (C * r^n * (b * M x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bb x) (by positivity)) ha.le
    _ = _ := by ring

theorem point_subset [NeZero d] (A : Family m d) (h : IsNorm N) (g : IsNorm M) (x) :
    pointRates A N x ⊆ pointRates A M x := by
  rintro r ⟨hr,σ,C,hC,b⟩
  obtain ⟨D,hD,t⟩ := transfer A h g hr hC
  exact ⟨hr,σ,D,hD,t σ x b⟩

theorem common_subset [NeZero d] (A : Family m d) (h : IsNorm N) (g : IsNorm M) :
    commonRates A N ⊆ commonRates A M := by
  rintro r ⟨hr,σ,C,hC,b⟩
  obtain ⟨D,hD,t⟩ := transfer A h g hr hC
  exact ⟨hr,σ,D,hD,fun x => t σ x (b x)⟩

theorem common_point (A : Family m d) (N : Vec d → ℝ) (x) :
    commonRates A N ⊆ pointRates A N x := by
  rintro r ⟨hr,σ,C,hC,b⟩
  exact ⟨hr,σ,C,hC,b x⟩

theorem point_bdd (A : Family m d) (N : Vec d → ℝ) (x) : BddBelow (pointRates A N x) :=
  ⟨0, fun _ hv => hv.1.le⟩

theorem columns [NeZero d] (h : IsNorm N) :
    ∃ K > 0, ∀ P : Mat d, op N P ≤ K * ∑ i, N (P.mulVec (axis i)) := by
  obtain ⟨K,hK,bK⟩ := h.dominates pi_norm
  refine ⟨K,hK,fun P => h.op_le P fun x => ?_⟩
  calc
    N (P.mulVec x) = N (∑ i, x i • P.mulVec (axis i)) := by
      conv => lhs; rw [← basis_sum x, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul]
    _ ≤ ∑ i, N (x i • P.mulVec (axis i)) := h.sum_le _ _
    _ ≤ ∑ i, (K * N x) * N (P.mulVec (axis i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [h.smul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm x i).trans (bK x)) (h.nn _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem uniform_on_basis [NeZero d] (h : IsNorm N) (hr : 0 < r)
    (b : ∀ i, ∃ C > 0, boundedAt A N r C σ (axis i)) :
    ∃ C > 0, ∀ x, boundedAt A N r C σ x := by
  choose C pos bd using b
  obtain ⟨K,hK,bK⟩ := columns h
  let D := ∑ i, C i * N (axis i)
  have hd : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (pos i).le (h.nn _)
  refine ⟨K * D + 1, by positivity, ?_⟩
  intro x n
  refine (h.apply_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (h.nn _))
  apply (bK _).trans
  calc
    _ ≤ K * ∑ i, C i * r^n * N (axis i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => bd i n) hK.le
    _ = K * D * r^n := by
      unfold D
      rw [mul_assoc, Finset.sum_mul]
      simp_rw [mul_right_comm _ (r^n)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

section
variable [NeZero m] [NeZero d]

theorem common_ne (A : Family m d) (h : IsNorm N) : (commonRates A N).Nonempty := by
  obtain ⟨R,hR,b⟩ := global_bound A h
  refine ⟨R,zero_lt_one.trans_le hR,fun _ => 0,1,zero_lt_one,fun x n => ?_⟩
  rw [one_mul]
  refine (h.apply_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (h.nn _))
  simpa using b (first (fun _ => 0) n)

theorem point_ne (A : Family m d) (h : IsNorm N) (x) : (pointRates A N x).Nonempty :=
  (common_ne A h).mono (common_point A N x)

theorem L_glb (A : Family m d) (h : IsNorm N) : IsGLB (commonRates A N) (L A) := by
  have e := Set.Subset.antisymm (common_subset A h eucl_norm) (common_subset A eucl_norm h)
  rw [e]
  exact isGLB_csInf (common_ne A eucl_norm) ⟨0,fun _ hv => hv.1.le⟩

theorem L_nn (A : Family m d) : 0 ≤ L A :=
  (L_glb A eucl_norm).2 fun _ hv => hv.1.le

theorem point_le_L (A : Family m d) (h : IsNorm N) (x) : sInf (pointRates A N x) ≤ L A :=
  (L_glb A h).2 fun _ hv => csInf_le (point_bdd A N x) (common_point A N x hv)

theorem F_lub (A : Family m d) (h : IsNorm N) :
    IsLUB {v | ∃ x : Vec d, x ≠ 0 ∧ v = sInf (pointRates A N x)} (F A) := by
  have e (x) := Set.Subset.antisymm (point_subset A h eucl_norm x) (point_subset A eucl_norm h x)
  simp_rw [e]
  refine isLUB_csSup ⟨_,axis 0,axis_ne _,rfl⟩ ⟨L A,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact point_le_L _ eucl_norm x

theorem point_le_F (A : Family m d) (h : IsNorm N) {x} (hx : x ≠ 0) :
    sInf (pointRates A N x) ≤ F A := (F_lub A h).1 ⟨x,hx,rfl⟩

theorem F_nn (A : Family m d) : 0 ≤ F A :=
  (le_csInf (point_ne A eucl_norm (axis 0)) fun _ hv => hv.1.le).trans
    (point_le_F A eucl_norm (axis_ne 0))

theorem F_le_L (A : Family m d) : F A ≤ L A := by
  apply (F_lub A eucl_norm).2
  rintro _ ⟨x,_,rfl⟩
  exact point_le_L _ eucl_norm x

theorem L_le (h : IsNorm N) (hr : 0 < r) (hc : 0 < C)
    (b : ∀ x, boundedAt A N r C σ x) : L A ≤ r :=
  (L_glb A h).1 ⟨hr,σ,C,hc,b⟩

theorem F_le (h : IsNorm N) (hr : 0 < r) (b : ∀ x, ∃ σ C, 0 < C ∧ boundedAt A N r C σ x) :
    F A ≤ r := by
  apply (F_lub A h).2
  rintro _ ⟨x,_,rfl⟩
  exact csInf_le (point_bdd A N x) ⟨hr,b x⟩

theorem point_below (h : IsNorm N) (hr : F A < r) {x : Vec d} (hx : x ≠ 0) :
    ∃ s ∈ pointRates A N x, s < r :=
  exists_lt_of_csInf_lt (point_ne A h x) ((point_le_F A h hx).trans_lt hr)

theorem common_below (h : IsNorm N) (hr : L A < r) :
    ∃ s ∈ commonRates A N, s < r := by
  obtain ⟨s,hs,_,b⟩ := (L_glb A h).exists_between hr
  exact ⟨s,hs,b⟩

end

theorem geometric_decay (hs : 0 ≤ s) (hr : s < r) (D : ℝ) :
    Tendsto (fun n : ℕ => D * s^n / r^n) atTop (𝓝 0) := by
  have hp := hs.trans_lt hr
  simpa only [div_pow, mul_div_assoc, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hp.le)
      ((div_lt_one hp).mpr hr)).const_mul D

theorem geometric_lt (hs : 0 ≤ s) (hr : s < r) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D * s^n < r^n := by
  filter_upwards [(geometric_decay hs hr D).eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact (div_lt_one (pow_pos (hs.trans_lt hr) _)).mp hn

theorem bounded_decay (h : IsNorm N) (hs : 0 ≤ s) (hr : s < r)
    (b : boundedAt A N s C σ x) : decays A N r σ x := by
  have hp := hs.trans_lt hr
  apply squeeze_zero (fun n => div_nonneg (h.nn _) (pow_nonneg hp.le n)) _
    (geometric_decay hs hr (C * N x))
  intro n
  exact div_le_div_of_nonneg_right (by rw [mul_right_comm]; exact b n) (pow_nonneg hp.le n)

theorem prove_rates :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    (commonRates A N).Nonempty ∧ (∀ x, (pointRates A N x).Nonempty) ∧
    IsGLB (commonRates A N) (L A) ∧
    IsGLB {r | 0 < r ∧ ∃ σ, ∀ x, ∃ C > 0, boundedAt A N r C σ x} (L A) ∧
    IsLUB {v | ∃ x : Vec d, x ≠ 0 ∧ v = sInf (pointRates A N x)} (F A) ∧
    0 ≤ F A ∧ F A ≤ L A := by
  intro m d hm hd A N h
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨common_ne A h, point_ne A h, L_glb A h, ?_, F_lub A h, F_nn A, F_le_L A⟩
  have e : {r | 0 < r ∧ ∃ σ, ∀ x, ∃ C > 0, boundedAt A N r C σ x} = commonRates A N := by
    ext r
    constructor
    · rintro ⟨hr,σ,b⟩
      exact ⟨hr,σ,uniform_on_basis h hr fun i => b (axis i)⟩
    · rintro ⟨hr,σ,C,hC,b⟩
      exact ⟨hr,σ,fun x => ⟨C,hC,b x⟩⟩
  rw [e]
  exact L_glb _ h

end FeedbackProof
end
