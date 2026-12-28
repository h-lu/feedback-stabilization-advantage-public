module

public import FeedbackRates.Proofs.StepCosts

/-!
# Digit sets at a prescribed exceptional level

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {K : ℕ} {R D C s γ : ℝ}

def stepSet (m K : ℕ) (R s t L C : ℝ) :=
  {z ∈ Icc (-C) C | ∃ w : Word m, (w.length:ℝ) ≤ L ∧ ∀ x, s*act K w x = t/R*x + z}

theorem exceptional_step (hm : 2 ≤ m) (hk : admissibleK m K) (O : Overlap m K)
    (hg : γ ≤ 1/2) (hD : (m:ℝ)*K ≤ D) (hr : 1 ≤ R)
    (hs : s ∈ Icc 1 D) (hc : D*O.y+((m:ℝ)*K)/((m:ℝ)*K-1) ≤ C)
    (u : 50*D*O.y ≤ R) (small : eta γ R < O.y-O.x)
    (l z : ℕ) (h : R^3*O.θ^l ≤ 1) (V : R*s*O.θ^l*((m:ℝ)*K)^z ∈ Icc 1 ((m:ℝ)*K))
    (L : ℝ) (cost : ((z+l*O.len:ℕ):ℝ) ≤ L) :
    ∃ t ∈ Icc 1 D, ∃ Z ⊆ Icc (-C) C, net Z (eta γ R) R ∧ realizes m K R s t L Z := by
  let a := (m:ℝ)*K
  let E := R*s*O.θ^l*a^z
  let v := s*O.θ^l*(a^z-1)/(a-1)
  have pθ : 0 < O.θ := by linarith [O.half]
  have ps := zero_lt_one.trans_le hs.1
  have pd := ps.trans_le hs.2
  have pr := zero_lt_one.trans_le hr
  have py := O.px.trans O.xy
  have ha : 1 < a := (affine_params hm hk).2.2.1
  have vb : v ∈ Icc 0 (a/(a-1)) := reset_shift hr ha (by positivity) (by
    rw [← mul_assoc R s]; exact V.2)
  have err := reset_error (l := l) hg hr pθ h (show 50*s*O.y ≤ R by
    exact le_trans (by gcongr; exact hs.2) u)
  refine ⟨E,⟨V.1,V.2.trans hD⟩,stepSet m K R s E L C,fun _ h => h.1,?_,fun _ h => h.2⟩
  refine ⟨s*O.x+v,fun t ht => ?_⟩
  let x := (t-v)/s
  have hx : x ∈ Icc O.x O.y := by
    constructor
    · rw [le_div_iff₀ ps]; linarith [ht.1]
    rw [div_le_iff₀ ps]
    nlinarith [ht.2,hs.1,O.xy]
  have e : s*x = t-v := mul_div_cancel₀ _ ps.ne'
  obtain ⟨y,w,hy,lw,actw⟩ := O.run l x hx
  let Z := s*x-s*O.θ^l*y+v
  have bnd : Z ∈ Icc (-C) C := by
    have nn : 0 < y := O.px.trans_le hy.1
    have xx : 0 < x := O.px.trans_le hx.1
    have r : s*O.θ^l*y ≤ D*O.y := mul_le_mul
      ((mul_le_of_le_one_right ps.le (pow_le_one₀ pθ.le O.lt.le)).trans hs.2) hy.2 nn.le pd.le
    change D*O.y+a/(a-1) ≤ C at hc
    have b : s*x ≤ D*O.y := mul_le_mul hs.2 hx.2 xx.le pd.le
    unfold Z
    constructor <;> linarith [vb.1,vb.2,show 0 ≤ s*O.θ^l*y by positivity,mul_pos ps xx]
  refine ⟨Z,⟨bnd, List.replicate z (hi hm) ++ w,?_,fun r => ?_⟩,?_⟩
  · rwa [List.length_append,List.length_replicate,lw]
  · rw [act_append,actw,act_high_pow hm hk]
    unfold Z E v a
    field_simp
    ring
  rw [show Z-t = -(s*O.θ^l*y) by unfold Z; linarith,abs_neg,
    abs_of_nonneg (mul_nonneg (by positivity) (O.px.le.trans hy.1))]
  exact le_trans (mul_le_mul_of_nonneg_left hy.2 (by positivity)) err

theorem one_level (hm : 2 ≤ m) (hk : admissibleK m K) (pg : 0 < γ) (hg : γ ≤ 1/2) :
    ∃ D C : ℝ, 1 ≤ D ∧ D ≤ C ∧ ∀ᶠ R in atTop, ∀ s ∈ Icc 1 D, ∀ P : Prop,
      ∃ t ∈ Icc 1 D, ∃ Z ⊆ Icc (-C) C,
        (¬ P → Z = {0}) ∧ (P → net Z (eta γ R) R) ∧
        realizes m K R s t (Real.log R / Real.log ((K:ℝ)/m) + C +
          (by classical exact if P then C * Real.log R else 0)) Z := by
  classical
  obtain ⟨O⟩ := overlap_exists hm hk
  obtain ⟨mp,k,ha,_,_⟩ := affine_params hm hk
  let a := (m:ℝ)*K
  let D := max a ((((m:ℝ)/K)^2)⁻¹)
  have hD : a ≤ D := le_max_left _ _
  have pD : 1 ≤ D := ha.le.trans hD
  have pθ : 0 < O.θ := by linarith [O.half]
  obtain ⟨B,b⟩ := reset_plan pθ O.lt ha O.len
  let M := Real.log D / Real.log ((K:ℝ)/m)
  let C := max (max D M) (max B (D*O.y+a/(a-1)))
  have mC : M ≤ C := le_max_of_le_left (le_max_right _ _)
  have dC : D ≤ C := le_max_of_le_left (le_max_left _ _)
  have pc := zero_lt_one.trans_le (pD.trans dC)
  refine ⟨D,C,pD,dC,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (50*D*O.y),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (eta_small pg).eventually_lt_const (sub_pos.mpr O.xy)] with R hr h1 lr e
  have r := pD.trans hr
  intro s hs P
  by_cases f : P
  · obtain ⟨l,z,h,bz,c⟩ := b R s lr r hs.1 (hs.2.trans hr)
    have cost : ((z+l*O.len:ℕ):ℝ) ≤ C*Real.log R :=
      c.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (zero_le_one.trans lr))
    obtain ⟨t,ht,Z,sZ,nZ,w⟩ := exceptional_step hm hk O hg hD r hs
      (show D*O.y+a/(a-1) ≤ C from le_max_of_le_right (le_max_right _ _)) h1 e l z h bz _ cost
    refine ⟨t,ht,Z,sZ,fun h => (h f).elim,fun _ => nZ,w.mono ?_⟩
    simp only [ite_eq_left f]
    have := Real.log_pos ((one_lt_div (zero_lt_one.trans mp)).mpr k)
    have := zero_le_one.trans lr
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨t,ht,w⟩ := ordinary_word hm hk r hs (le_max_right _ _)
  exact ⟨t,ht,{0},singleton_subset_iff.mpr ⟨neg_nonpos.mpr pc.le,pc.le⟩,fun _ => rfl,
    fun h => (f h).elim,w.mono (by simp only [ite_eq_right f,add_zero]; exact add_le_add_right mC _)⟩

end FeedbackProof
end
