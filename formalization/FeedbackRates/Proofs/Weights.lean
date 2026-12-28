module

public import FeedbackRates.Proofs.Discrepancy

/-!
# Using the interval mass estimate at the short and intermediate scales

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

structure Weights (T : Finset ℝ) (ν : ℝ → ℝ) (M γ R : ℝ) : Prop where
  sub : ∀ y ∈ T, y ∈ Icc (-M) M
  nn : ∀ y, 0 ≤ ν y
  sum : ∑ y ∈ T, ν y = 1
  mass : ∀ x r : ℝ, 0 ≤ r →
    ∑ y ∈ T, ν y * hit r (y-x) ≤ M * (2*r + R⁻¹)^γ

theorem get_weights (h : massY Y M γ R) :
    ∃ (T : Finset ℝ) (ν : ℝ → ℝ), Y = ↑T ∧ Weights T ν M γ R := by
  obtain ⟨fin,b,_,ν,nn,supp,e,mass⟩ := h
  let T := fin.toFinset
  have sub : Function.support ν ⊆ ↑T := by
    intro x hx
    exact fin.mem_toFinset.mpr (by_contra fun g => hx (supp x g))
  rw [finsum_eq_sum_of_support_subset ν sub] at e
  refine ⟨T,ν,fin.coe_toFinset.symm,fun y hy => b (fin.mem_toFinset.mp hy),nn,e,?_⟩
  intro x r pr
  let I := Icc (x-r) (x+r)
  have bound := mass (x-r) (x+r) (by linarith)
  have eq : (∑ᶠ y ∈ I, ν y) = ∑ y ∈ T, ν y * hit r (y-x) := by
    have h (y : ℝ) : (∑ᶠ _ : y ∈ I, ν y) = ν y * hit r (y-x) := by
      have f : |y-x| ≤ r ↔ y ∈ I := by
        rw [abs_le,show I = Icc _ _ from rfl,mem_Icc]
        constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
      by_cases a : y ∈ I <;> simp [hit,f,a]
    simp_rw [h]
    apply finsum_eq_sum_of_support_subset
    intro y hy
    exact sub (left_ne_zero_of_mul (show ν y * hit r (y-x) ≠ 0 from hy))
  rwa [← eq,show 2*r = (x+r)-(x-r) by ring]

theorem get_spacing (m : 2 ≤ M) (pg : 0 < γ) (g : γ ≤ 1/2) (hr : 1 ≤ R)
    (h : separatedX X M γ R) : ∃ S : Finset ℝ, X = ↑S ∧ Spacing S M γ R := by
  obtain ⟨f,s,c,b⟩ := h
  rw [Set.ncard_eq_toFinset_card X f] at c
  exact ⟨f.toFinset,f.coe_toFinset.symm,m,pg,g,hr,fun x hx => s (f.mem_toFinset.mp hx),
    c,fun _ hx _ hy => b _ (f.mem_toFinset.mp hx) _ (f.mem_toFinset.mp hy)⟩

theorem Spacing.weighted_hit (p : Spacing S M γ R) (w : Weights T ν M γ R)
    (x : ℝ) {r : ℝ} (hr : R⁻¹ ≤ r) :
    ∑ y ∈ T, ν y * hit r (y-x) ≤ 3*M*r^γ := by
  have pr := p.pr
  have h := (inv_pos.mpr pr).trans_le hr
  apply (w.mass x r h.le).trans
  apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (show 2*r+R⁻¹ ≤ 3*r by linarith) p.pg.le) p.pm.le)
  have t : (3:ℝ)^γ ≤ 3 := Real.rpow_le_self_of_one_le (by norm_num) (by linarith [p.g])
  rw [Real.mul_rpow (by norm_num) h.le,← mul_assoc,mul_comm M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t p.pm.le) (by positivity)

theorem Spacing.loss_bound (p : Spacing S M γ R) (w : Weights T ν M γ R) (x : ℝ) :
    ∑ y ∈ T, ν y * loss γ R (y-x) ≤ 7*M*R^(-125*delta γ) := by
  have pr := p.pr
  have pm := p.pm
  have pe := p.pe
  have e1 : (R⁻¹)^γ / eta γ R ≤ R^(-125*delta γ) := by
    rw [Real.inv_rpow pr.le,← Real.rpow_neg pr.le,eta,← Real.rpow_sub pr]
    apply Real.rpow_le_rpow_of_exponent_le p.big
    unfold delta
    nlinarith [p.g,p.pg]
  have e2 : mid γ R ^ γ = R^(-125*delta γ) := by
    rw [mid,← Real.rpow_mul pr.le,delta]; congr 1; ring
  have e3 : mid γ R ≤ M * R^(-125*delta γ) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (show 1 ≤ M by linarith [p.param]))
    apply Real.rpow_le_rpow_of_exponent_le p.big
    unfold delta
    nlinarith [p.g,p.pg]
  simp only [loss,mul_add,Finset.sum_add_distrib,← mul_div_assoc,← Finset.sum_div,
    ← Finset.sum_mul,w.sum,one_mul]
  have small := div_le_div_of_nonneg_right (p.weighted_hit w x le_rfl) pe.le
  rw [mul_div_assoc] at small
  have med := p.weighted_hit w x (mid_lo p.big p.g)
  rw [e2] at med
  linarith [mul_le_mul_of_nonneg_left e1 pm.le]

end Net
end FeedbackProof
end
