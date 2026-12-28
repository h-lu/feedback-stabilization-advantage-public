module

public import FeedbackRates.Proofs.Interval
public import FeedbackRates.Proofs.Exceptional

/-!
# One tuple of dilations for all levels and its perturbation tolerance

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open MeasureTheory Net
namespace Steer
variable {M γ R C : ℝ} {X : Set ℝ} {N n : ℕ}

theorem common_choice (hN : 0 < N) (q : 0 < C)
    (G : Fin N → Set (Vec n)) (me : ∀ i, MeasurableSet (G i))
    (sub : ∀ i, G i ⊆ unitBox n)
    (b : ∀ i, 1-C ≤ volume.real (G i)) :
    ∃ (u : Vec n) (E : Finset (Fin N)), u ∈ unitBox n ∧
      (E.card : ℝ) ≤ 2*C*N ∧ ∀ i ∉ E, u ∈ G i := by
  classical
  let f (i) := (G i).indicator (1 : Vec n → ℝ)
  have fi (i) : Integrable (f i) := ind_int (me i)
    (measure_ne_top_of_subset (sub _) (box_compact n).measure_lt_top.ne)
  have avg : (N:ℝ)*(1-C) ≤ ∫ u in unitBox n, ∑ i, f i u := by
    rw [integral_finsetSum _ (fun i _ => (fi i).integrableOn)]
    apply le_trans (le_of_eq (by simp [mul_sub] : (N:ℝ)*(1-C) = ∑ _ : Fin N, (1-C)))
    apply Finset.sum_le_sum
    intro i _
    change 1-C ≤ ∫ u in unitBox n, (G i).indicator (fun _ => (1:ℝ)) u
    rw [setIntegral_indicator (me i),inter_eq_right.mpr (sub i),setIntegral_const,smul_eq_mul,mul_one]
    exact b i
  by_contra! h
  have pointwise (u : Vec n) (hu : u ∈ unitBox n) :
      ∑ i, f i u ≤ (N:ℝ)-2*C*N := by
    let E := Finset.univ.filter fun i => u ∉ G i
    have ne : ¬ (E.card:ℝ) ≤ 2*C*N := by
      intro le
      obtain ⟨i,hi,ni⟩ := h u E hu le
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni⟩)
    have card : (∑ i, f i u) + (E.card:ℝ) = N := by
      simp only [f,Set.indicator,Pi.one_apply,Finset.sum_boole,E,← Nat.cast_add]
      rw [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]
    linarith
  have upper := setIntegral_mono_on (integrable_finsetSum _ (fun i _ => fi i)).integrableOn
    (integrableOn_const (box_compact n).measure_lt_top.ne) (box_compact n).isClosed.measurableSet pointwise
  rw [setIntegral_const,Net.box_volume,one_smul] at upper
  nlinarith [show 0 < (N:ℝ) from by exact_mod_cast hN]

theorem good_levels (pm : 2 ≤ M) (pg : 0 < γ) (g : γ ≤ 1/2) :
    ∃ (C R₀ : ℝ), 0 < C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ X, separatedX X M γ R →
    ∀ N : ℕ, 0 < N → ∀ Y : Fin N → Set ℝ, (∀ i, massY (Y i) M γ R) →
      ∃ (α : Vec (stages γ + 1)) (E : Finset (Fin N)),
        (∀ i, width M γ R ≤ α i ∧ α i ≤ 2) ∧
        (E.card : ℝ) ≤ C * R^(-delta γ/2) * N ∧
        ∀ i ∉ E, net (sumDigits X (Y i) α) (eta γ R) R := by
  obtain ⟨C,R₀,pc,h,all⟩ := prove_intervalNet M γ pm pg g
  refine ⟨2*C,R₀,by positivity,h,fun R hr X hx N hn Y hy => ?_⟩
  have pr := zero_lt_one.trans_le (h.trans hr)
  let G (i : Fin N) := goodNet X (Y i) M γ R
  have sub (i) : G i ⊆ unitBox (stages γ+1) := fun _ hu => in_box.mpr hu.1
  have b (i) : 1-C*R^(-delta γ/2) ≤ volume.real (G i) := by
    exact (ENNReal.ofReal_le_iff_le_toReal
      (measure_ne_top_of_subset (sub i) (box_compact _).measure_lt_top.ne)).mp
        (all R hr X (Y i) hx (hy i)).2
  obtain ⟨u,E,hu,card,good⟩ := common_choice hn (by positivity : 0 < C*R^(-delta γ/2)) G
    (fun i => (all R hr X (Y i) hx (hy i)).1) sub b
  refine ⟨dilation M γ R u,E,?_,by linarith,fun i hi => (good i hi).2⟩
  have pj : 1 ≤ (stages γ:ℝ) := by exact_mod_cast stages_pos pg g
  have pe : eta γ R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (h.trans hr) (by linarith)
  have pb := eta_pos γ pr
  have pw : 0 < width M γ R := by unfold width; positivity
  have bw : width M γ R ≤ 1 := by
    rw [width,div_le_one (by positivity)]
    nlinarith
  intro i
  obtain ⟨lo,hi⟩ := in_box.mp hu i
  unfold dilation
  split
  · constructor <;> linarith
  change width M γ R ≤ (1+u i)*width M γ R ∧ (1+u i)*width M γ R ≤ 2
  constructor <;> nlinarith

end Steer
end FeedbackProof
end

