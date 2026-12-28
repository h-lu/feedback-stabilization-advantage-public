module

public import FeedbackRates.Proofs.NetEvent

/-!
# Conditional volume on a cube by peeling off its first coordinate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
namespace Net
open MeasureTheory
variable {n k : ℕ} {X Y : Set ℝ} {M γ R η ρ : ℝ}

def prob (E : Set (Vec n)) := volume.real (unitBox n ∩ E)

theorem prob_nn (E : Set (Vec n)) : 0 ≤ prob E := ENNReal.toReal_nonneg

theorem prob_full {E : Set (Vec n)} (h : unitBox n ⊆ E) : prob E = 1 := by
  rw [prob,inter_eq_left.mpr h,box_volume]

theorem prob_upper (E : Set (Vec n)) : prob E ≤ 1 :=
  (measureReal_mono (μ := volume) inter_subset_left (box_compact n).measure_lt_top.ne).trans_eq
    (box_volume n)

def slice (E : Set (Vec (n+1))) (x : ℝ) := {u : Vec n | (Fin.cons x u : Vec (n+1)) ∈ E}

theorem slice_ms {E : Set (Vec (n+1))} (me : MeasurableSet E) (x : ℝ) :
    MeasurableSet (slice E x) := by
  apply me.preimage (f := fun u : Vec n => (Fin.cons x u : Vec (n+1)))
  apply Continuous.measurable
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]; exact continuous_const
  · simp only [Fin.cons_succ]; exact continuous_apply _

theorem ind_int {A : Type*} [MeasurableSpace A] {μ : Measure A} {S : Set A}
    (mS : MeasurableSet S) (fin : μ S ≠ ⊤) :
    Integrable (S.indicator (1 : A → ℝ)) μ :=
  (integrable_indicator_iff mS).mpr (integrableOn_const fin)

abbrev U := Icc (0:ℝ) 1

theorem unit_vol : volume.real U = 1 := by
  simp [U,measureReal_def,Real.volume_Icc]

theorem unit_int (c : ℝ) : ∫ _ : ℝ in U, c = c := by
  rw [setIntegral_const,unit_vol,one_smul]

theorem unit_const (c : ℝ) : IntegrableOn (fun _ => c) U :=
  integrableOn_const isCompact_Icc.measure_lt_top.ne

theorem prob_split {E : Set (Vec (n+1))} (me : MeasurableSet E) :
    IntegrableOn (fun x => prob (slice E x)) U ∧
      (∫ x in U, prob (slice E x)) = prob E := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have ep : MeasurePreserving e.symm (volume.prod volume) volume :=
    MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
  have ec (x : ℝ) (u : Vec n) : e.symm (x,u) = (Fin.cons x u : Vec (n+1)) := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  let S := unitBox (n+1) ∩ E
  have ms : MeasurableSet S := measurableSet_Icc.inter me
  let f := S.indicator (1 : Vec (n+1) → ℝ)
  have fi : Integrable f := ind_int ms
    (measure_ne_top_of_subset inter_subset_left (box_compact (n+1)).measure_lt_top.ne)
  have g : Integrable (fun p => f (e.symm p)) (volume.prod volume) :=
    ep.integrable_comp_of_integrable fi
  have eq : (fun x => ∫ u : Vec n, f (e.symm (x,u))) =
      U.indicator (fun x => prob (slice E x)) := by
    ext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx,prob,← integral_indicator_one ((box_compact n).isClosed.measurableSet.inter (slice_ms me x))]
      apply integral_congr_ae
      filter_upwards with u
      by_cases b : u ∈ unitBox n ∩ slice E x
      · rw [Set.indicator_of_mem b]
        exact Set.indicator_of_mem (by rw [ec]; exact ⟨box_cons.mpr ⟨hx,b.1⟩,b.2⟩ :
          e.symm (x,u) ∈ S) (1 : Vec (n+1) → ℝ)
      rw [Set.indicator_of_notMem b]
      exact Set.indicator_of_notMem (by rw [ec]; intro k; exact b ⟨(box_cons.mp k.1).2,k.2⟩ :
        e.symm (x,u) ∉ S) _
    rw [Set.indicator_of_notMem hx]
    simp [f,S,ec,box_cons,hx]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Icc,← eq]
    exact g.integral_prod_left
  rw [← integral_indicator measurableSet_Icc,← eq,← integral_prod _ g,ep.integral_comp' f]
  exact integral_indicator_one ms

theorem prob_by_slices {E : Set (Vec (n+1))} (me : MeasurableSet E)
    {f : ℝ → ℝ} (fi : IntegrableOn f U) (b : ∀ x ∈ U, f x ≤ prob (slice E x)) :
    (∫ x in U, f x) ≤ prob E := by
  rw [← (prob_split me).2]
  exact setIntegral_mono_on fi (prob_split me).1 measurableSet_Icc b

end Net
end FeedbackProof
end
