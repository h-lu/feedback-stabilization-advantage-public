module

public import FeedbackRates.Proofs.Locate

/-!
# A uniform lower bound for the volume of the good set of dilations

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

variable {S T : Finset ℝ} {ν : ℝ → ℝ}

theorem accepts_head (X Y : Set ℝ) (M γ R : ℝ) {u : ℝ} (hu : u ∈ U) :
    accepts (slice (goodNet X Y M γ R) u) (next X Y (1+u)) Y (eta γ R) R (width M γ R) := by
  intro v hv h
  refine ⟨in_box.mp (box_cons.mpr ⟨hu,hv⟩),?_⟩
  rw [sum_cons]
  simpa [dilation,width] using h

theorem Spacing.head_prob (p : Spacing S M γ R) (w : Weights T ν M γ R)
    (mY : massY (↑T) M γ R) (hr : 10 ≤ R) (u : ℝ) (hu : u ∈ U) :
    (1 - shiftCost M γ * R^(-delta γ/2)) - (32*M*R^(2*delta γ))*energy S T ν γ R u ≤
      prob (slice (goodNet (↑S) (↑T) M γ R) u) := by
  have pm := p.pm
  have pr := p.pr
  rcases lt_or_ge ((32*M*R^(2*delta γ))*energy S T ν γ R u) 1 with low|high
  · obtain ⟨a,b,H,room,ms,fin,vol,cov⟩ := p.locate w hu low
    apply le_trans (sub_le_self _ (mul_nonneg (by positivity) (energy_nn _ _ _ _ _ _)))
    have me := (good_closed S.finite_toSet T.finite_toSet pr (M := M) (γ := γ)).measurableSet
    exact shifts_done p.param p.pg p.g hr (slice_ms me _) (accepts_head _ _ _ _ _ hu) mY
      ms fin vol cov room
  have h : 0 ≤ shiftCost M γ * R^(-delta γ/2) := by unfold shiftCost; positivity
  exact le_trans (by linarith) (prob_nn _)

def totalCost (M γ : ℝ) := shiftCost M γ + 32*1442*M^3

theorem Spacing.complete (p : Spacing S M γ R) (w : Weights T ν M γ R)
    (mY : massY (↑T) M γ R) (hr : 10 ≤ R) :
    1 - totalCost M γ * R^(-delta γ/2) ≤ prob (goodNet (↑S) (↑T) M γ R) := by
  have pm := p.pm
  have pr := p.pr
  let B := 32*M*R^(2*delta γ)
  have me := (good_closed S.finite_toSet T.finite_toSet pr (M := M) (γ := γ)).measurableSet
  have h := prob_by_slices me ((unit_const _).sub ((p.energy_i T ν).const_mul B))
    (p.head_prob w mY hr)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (unit_const _) ((p.energy_i T ν).const_mul B),unit_int,integral_const_mul] at h
  have b : B*(∫ u in U, energy S T ν γ R u) ≤ 32*1442*M^3 * R^(-delta γ/2) := by
    apply (mul_le_mul_of_nonneg_left (p.energy_avg w) (by unfold B; positivity)).trans
    calc
      _ = 32*1442*M^3 * (R^(2*delta γ) * R^(-124*delta γ)) := by unfold B; ring
      _ ≤ _ := by
        rw [← Real.rpow_add pr]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le p.big (by linarith [delta_pos p.pg])) (by positivity)
  unfold totalCost
  exact le_trans (by linarith) h

end Net

open Net MeasureTheory

theorem prove_intervalNet :
  ∀ M γ : ℝ, 2 ≤ M → 0 < γ → γ ≤ 1/2 →
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ X Y : Set ℝ,
      separatedX X M γ R → massY Y M γ R →
        MeasurableSet (goodNet X Y M γ R) ∧
        ENNReal.ofReal (1 - C * R ^ (-delta γ / 2)) ≤ MeasureTheory.volume (goodNet X Y M γ R) := by
  intro M γ hm pg g
  have pm : 0 < M := by linarith
  refine ⟨totalCost M γ,10,by unfold totalCost shiftCost; positivity,by norm_num,?_⟩
  intro R hr X Y hx hy
  have pr : 0 < R := by linarith
  have m := (good_closed hx.1 hy.1 pr (M := M) (γ := γ)).measurableSet
  obtain ⟨S,rfl,p⟩ := get_spacing hm pg g (by linarith : 1 ≤ R) hx
  obtain ⟨T,ν,rfl,w⟩ := get_weights hy
  have sub : goodNet (↑S) (↑T) M γ R ⊆ unitBox (stages γ + 1) :=
    fun _ h => in_box.mpr h.1
  have b := p.complete w hy hr
  rw [prob,inter_eq_right.mpr sub,measureReal_def] at b
  exact ⟨m,(ENNReal.ofReal_le_of_le_toReal b)⟩

end FeedbackProof
end
