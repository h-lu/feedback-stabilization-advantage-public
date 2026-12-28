module

public import FeedbackRates.Proofs.StepCosts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Measurability of an interval covering event with finitely many centers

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

def unitBox (n : ℕ) : Set (Vec n) := Icc (fun _ => 0) (fun _ => 1)

theorem in_box {u : Vec n} : u ∈ unitBox n ↔ ∀ i, u i ∈ Icc (0:ℝ) 1 := by
  simp [unitBox,Pi.le_def,forall_and]

theorem box_compact (n : ℕ) : IsCompact (unitBox n) := isCompact_Icc

theorem box_volume (n : ℕ) : volume.real (unitBox n) = 1 := by
  rw [unitBox,measureReal_def,Real.volume_Icc_pi_toReal (fun _ => zero_le_one)]
  simp

theorem box_cons {u : Vec n} {x : ℝ} : (Fin.cons x u : Vec (n+1)) ∈ unitBox (n+1) ↔
    x ∈ Icc (0:ℝ) 1 ∧ u ∈ unitBox n := by
  rw [in_box,in_box,Fin.forall_fin_succ]
  simp

theorem closed_net {I : Type} [Finite I] {U : Set (Vec n)} (cu : IsCompact U)
    (v : I → Vec n → ℝ) (cv : ∀ i, Continuous (v i)) (hη : 0 ≤ η) :
    IsClosed {u ∈ U | ∃ a, ∀ t ∈ Icc a (a+η/2), ∃ i, |v i u - t| ≤ ρ} := by
  let S (i : I) (t : ℝ) (j : I) :=
    {p : Vec n × ℝ | |v j p.1 - (v i p.1 - p.2 + t)| ≤ ρ}
  let V (i : I) := (U ×ˢ Icc (-ρ) ρ) ∩ (⋂ t ∈ Icc 0 (η/2), ⋃ j, S i t j)
  have c (i) : IsCompact (V i) := by
    apply (cu.prod isCompact_Icc).inter_right
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro _
    apply isClosed_iUnion_of_finite
    intro j
    exact isClosed_le (((cv j).comp continuous_fst).sub
      ((((cv i).comp continuous_fst).sub continuous_snd).add continuous_const)).abs continuous_const
  have e : {u ∈ U | ∃ a, ∀ t ∈ Icc a (a+η/2), ∃ i, |v i u - t| ≤ ρ} =
      ⋃ i, Prod.fst '' V i := by
    ext u
    constructor
    · rintro ⟨hu,a,ha⟩
      obtain ⟨i,hi⟩ := ha a ⟨le_rfl,by linarith⟩
      refine mem_iUnion.mpr ⟨i,(u,v i u - a),⟨⟨hu,abs_le.mp hi⟩,?_⟩,rfl⟩
      apply mem_iInter₂.mpr
      intro t ht
      obtain ⟨j,hj⟩ := ha (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
      exact mem_iUnion.mpr ⟨j,by simpa [S] using hj⟩
    intro h
    obtain ⟨i,⟨u,w⟩,⟨⟨hu,_⟩,b⟩,rfl⟩ := mem_iUnion.mp h
    refine ⟨hu,v i u - w,fun t ht => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter₂.mp b (t-(v i u-w))
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    exact ⟨j,by simpa [S] using hj⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun i => ((c i).image continuous_fst).isClosed

theorem good_closed (fx : X.Finite) (fy : Y.Finite) (p : 0 < R) :
    IsClosed (goodNet X Y M γ R) := by
  let n := stages γ + 1
  let I := ↥X × (Fin n → ↥Y)
  let : Finite ↥X := fx
  let : Finite ↥Y := fy
  let v (i : I) (u : Vec n) := i.1.val - ∑ j, dilation M γ R u j * (i.2 j).val
  have cv (i) : Continuous (v i) := by
    unfold v dilation
    fun_prop
  have e (u : Vec n) : sumDigits X Y (dilation M γ R u) = Set.range (fun i => v i u) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(⟨x,hx⟩,fun i => ⟨y i,hy i⟩),rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,i.1.2,fun j => (i.2 j).1, fun j => (i.2 j).2,rfl⟩
  have c := closed_net (ρ := eta γ R/(50*R)) (box_compact n) v cv (eta_pos γ p).le
  simpa only [goodNet,net,e,in_box,Set.exists_range_iff] using c

end Net
end FeedbackProof
end
