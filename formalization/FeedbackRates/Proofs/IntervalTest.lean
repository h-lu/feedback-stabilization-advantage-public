module

public import FeedbackRates.Proofs.InfiniteRun

/-!
# Endpoint signs on the finite part of a possibly unbounded interval

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

variable {P Q : ℕ → ℕ} {B : ℕ → ℝ}

theorem not_both (S : Set ℝ) : ¬ bothSigns S ↔ ∃ σ : ℝ, |σ| = 1 ∧ ∀ x ∈ S, 0 ≤ σ*x := by
  constructor
  · intro e
    by_cases g : ∃ x ∈ S, x < 0
    · refine ⟨-1,by norm_num,fun y u => ?_⟩
      simpa using (le_of_not_gt fun h => e ⟨g,y,u,h⟩ : y ≤ 0)
    push Not at g
    exact ⟨1,abs_one,by simpa⟩
  rintro ⟨σ,t,k⟩ ⟨⟨y,u,i⟩,x,v,j⟩
  have g := k x v
  have m := k y u
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp t with rfl|rfl <;> linarith

def far (a r s v u : ℝ) := if r < a ∧ s < 1 then v + u * finite r s else u

theorem unbounded (h : seriesData a b r s) (g : ¬ (r < a ∧ s < 1)) : otherEnd a r s = ⊤ := by
  have e : r ≠ 1 := fun l => g ⟨l.trans_lt h.a1,h.small l.ge⟩
  simp [otherEnd,e,g]

theorem weak (h : seriesData a b r s) (v u σ : ℝ) :
    (∀ x ∈ interval a b r s, 0 ≤ σ * (v + u*x)) ↔
      0 ≤ σ * (v + u*star a b r s) ∧ 0 ≤ σ * far a r s v u := by
  have s' : star a b r s ∈ interval a b r s := ⟨min_le_left _ _,le_max_left _ _⟩
  refine ⟨fun t => ⟨t _ s',?_⟩,?_⟩
  · by_cases g : r < a ∧ s < 1
    · rw [far,ite_eq_left g]
      apply t
      simp only [interval,Set.mem_ofPred_eq,end_eq g.1 g.2]
      exact ⟨min_le_right _ _,le_max_right _ _⟩
    rw [far,ite_eq_right g]
    by_contra! k
    obtain ⟨x,e⟩ := exists_gt (max (star a b r s) (σ*v / -(σ*u)))
    obtain ⟨i,j⟩ := max_lt_iff.mp e
    rw [div_lt_iff₀ (neg_pos.mpr k)] at j
    have y : x ∈ interval a b r s := by
      simpa [interval,unbounded h g] using i.le
    linarith only [t x y,j]
  rintro ⟨t,k⟩ x m
  by_cases g : r < a ∧ s < 1
  · simp only [interval,Set.mem_ofPred_eq,end_eq g.1 g.2,min_le_iff,le_max_iff,
      EReal.coe_le_coe_iff] at m
    rw [far,ite_eq_left g] at k
    rcases le_total 0 (σ*u) with l|l
    · rcases m.1 with i|i
      · linarith only [t,mul_le_mul_of_nonneg_left i l]
      linarith only [k,mul_le_mul_of_nonneg_left i l]
    rcases m.2 with i|i
    · linarith only [t,mul_le_mul_of_nonpos_left i l]
    linarith only [k,mul_le_mul_of_nonpos_left i l]
  rw [far,ite_eq_right g] at k
  have f : star a b r s ≤ x := by simpa [interval,unbounded h g] using m
  linarith only [t,mul_le_mul_of_nonneg_left f k]

theorem test (h : seriesData a b r s) (u v : ℝ) :
    bothSigns ((fun x => v+u*x) '' interval a b r s) ↔
      (v+u*star a b r s)*far a r s v u < 0 := by
  rw [← not_iff_not,not_both,not_lt]
  simp only [Set.forall_mem_image,weak h]
  generalize v + u*star a b r s = x
  generalize far a r s v u = y
  constructor
  · rintro ⟨σ,t,l,k⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp t with rfl|rfl
    · simpa using mul_nonneg l k
    simpa using mul_nonneg l k
  intro e
  rcases le_total 0 x with m|m
  · rcases le_total 0 y with n|n
    · exact ⟨1,abs_one,by simpa,by simpa⟩
    rcases n.eq_or_lt with rfl|n
    · exact ⟨1,abs_one,by simpa,by simp⟩
    exact ⟨-1,by norm_num,by linarith [nonpos_of_mul_nonneg_left e n],by linarith⟩
  rcases le_total y 0 with n|n
  · exact ⟨-1,by norm_num,by linarith,by linarith⟩
  rcases n.eq_or_lt with rfl|n
  · exact ⟨-1,by norm_num,by linarith,by simp⟩
  exact ⟨1,abs_one,by linarith [nonneg_of_mul_nonneg_left e n],by linarith⟩

theorem chart_iff (h : seriesData a b r s) (c d' u v : ℝ) :
    chartGain a b r s c d' u v ↔
      (v+u*amp r c d'*star a b r s)*far a r s v (u*amp r c d') < 0 :=
  test h _ _

end Mech
end FeedbackProof
end
