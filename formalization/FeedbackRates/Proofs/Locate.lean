module

public import FeedbackRates.Proofs.Energy

/-!
# Finding a nearly filled interval by averaging its missing length over centers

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

variable {S T : Finset ℝ} {ν : ℝ → ℝ} {H : Set ℝ} {u r : ℝ}

theorem bump_shift (r x s t : ℝ) : bump r x (t+s) = bump r (x-s) t := by
  have e : t+s ∈ Icc (x-r) (x+r) ↔ t ∈ Icc (x-s-r) (x-s+r) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith
  simp only [bump,Set.indicator,e]

theorem flat_shift_set (S : Finset ℝ) (r s : ℝ) (H : Set ℝ) :
    (∫ t in H, flat S r (t+s)) =
      (∑ x ∈ S, volume.real (H ∩ Icc (x-s-r) (x-s+r)) * (2*r)⁻¹) / (S.card:ℝ) := by
  unfold flat
  simp_rw [bump_shift]
  rw [integral_div,integral_finsetSum S (fun x _ => (bump_i r (x-s)).integrableOn)]
  simp_rw [bump_set]

theorem mix_set (S T : Finset ℝ) (ν : ℝ → ℝ) (r u : ℝ) (H : Set ℝ) :
    (∫ t in H, mixture S T ν r u t) =
    ∑ y ∈ T, ν y * ((∑ x ∈ S, volume.real (H ∩
      Icc (x-(1+u)*y-r) (x-(1+u)*y+r)) * (2*r)⁻¹) / (S.card:ℝ)) := by
  unfold mixture
  rw [integral_finsetSum T (fun y _ => (((flat_i S r).comp_add_right ((1+u)*y)).const_mul
    (ν y)).integrableOn)]
  simp_rw [integral_const_mul,flat_shift_set]

theorem mix_cover {t : ℝ} (e : mixture S T ν r u t ≠ 0) :
    ∃ z ∈ next (↑S) (↑T) (1+u), |z-t| ≤ r := by
  by_contra! h
  apply e
  unfold mixture
  refine Finset.sum_eq_zero fun y hy => ?_
  unfold flat
  have z (x : ℝ) (hx : x ∈ S) : bump r x (t+(1+u)*y) = 0 := by
    rw [bump_shift]
    exact bump_zero (h _ ⟨x,hx,y,hy,rfl⟩)
  rw [Finset.sum_eq_zero z,zero_div,mul_zero]

def supportBox (M : ℝ) := Icc (-4*M) (4*M)

def dark (S T : Finset ℝ) (ν : ℝ → ℝ) (M γ R u : ℝ) :=
  supportBox M ∩ {t | mixture S T ν (fine γ R) u t = 0}

theorem dark_ms (S T : Finset ℝ) (ν : ℝ → ℝ) (M γ R u : ℝ) :
    MeasurableSet (dark S T ν M γ R u) :=
  measurableSet_Icc.inter (measurableSet_eq_fun (mix_ms _ _ _ _ _) measurable_const)

theorem dark_fin (S T : Finset ℝ) (ν : ℝ → ℝ) (M γ R u : ℝ) :
    volume (dark S T ν M γ R u) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left isCompact_Icc.measure_lt_top.ne

namespace Spacing
variable (p : Spacing S M γ R)
include p

theorem center_sub (w : Weights T ν M γ R) (hu : u ∈ U)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ T) :
    Icc (x-(1+u)*y-eta γ R) (x-(1+u)*y+eta γ R) ⊆ supportBox M := by
  have m := p.param
  have e := p.pe₁
  obtain ⟨l,h⟩ := w.sub _ hy
  have a := mul_le_mul_of_nonneg_left l (by linarith [hu.1] : 0 ≤ 1+u)
  have b := mul_le_mul_of_nonneg_left h (by linarith [hu.1] : 0 ≤ 1+u)
  apply Icc_subset_Icc <;> nlinarith [hu.2,(p.sub x hx).1,(p.sub x hx).2]

theorem large_missing (w : Weights T ν M γ R) (u : ℝ)
    (bad : ∀ x ∈ S, ∀ y ∈ T, eta γ R * R^(-delta γ) ≤
      volume.real (H ∩ Icc (x-(1+u)*y-eta γ R) (x-(1+u)*y+eta γ R))) :
    R^(-delta γ)/2 ≤ ∫ t in H, mixture S T ν (eta γ R) u t := by
  have pe := p.pe
  have ps := p.ps
  rw [mix_set]
  let b := R^(-delta γ)/2
  calc
    _ = ∑ y ∈ T, ν y * b := by rw [← Finset.sum_mul,w.sum,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (w.nn y)
      rw [le_div_iff₀ ps,mul_comm b,← nsmul_eq_mul,← Finset.sum_const]
      apply Finset.sum_le_sum
      intro x hx
      apply le_trans _ (mul_le_mul_of_nonneg_right (bad x hx y hy) (by positivity))
      exact le_of_eq (by unfold b; field_simp)


theorem energy_lower (T : Finset ℝ) (ν : ℝ → ℝ) (u : ℝ)
    (bad : R^(-delta γ)/2 ≤
      ∫ t in dark S T ν M γ R u, mixture S T ν (eta γ R) u t) :
    1 ≤ (32*M*R^(2*delta γ))*energy S T ν γ R u := by
  let H := dark S T ν M γ R u
  let f := mixture S T ν (fine γ R) u
  let g := mixture S T ν (eta γ R) u
  let c := R^(-delta γ)/(16*M)
  let e := fun t => (f t-g t)^2
  have pm := p.pm
  have pr := p.pr
  have pc : 0 < c := by unfold c; positivity
  have ei : Integrable e := p.sq_i T ν u
  have i : IntegrableOn (fun t => c^2) H := integrableOn_const (dark_fin S T ν M γ R u)
  have j : Integrable (fun t => 2*c*g t) := (mix_int S T ν (eta γ R) u).const_mul _
  have b : (∫ t in H, 2*c*g t) ≤ ∫ t in H, c^2 + e t := by
    refine setIntegral_mono_on j.integrableOn (i.add ei.integrableOn) (dark_ms S T ν M γ R u) ?_
    intro t ht
    have h : f t = 0 := ht.2
    rw [show e t = (f t-g t)^2 from rfl,h]
    nlinarith [sq_nonneg (c-g t)]
  rw [integral_const_mul,integral_add i ei.integrableOn,setIntegral_const,smul_eq_mul] at b
  have vol : volume.real H ≤ 8*M := by
    apply (measureReal_mono (s₂ := Icc (-4*M) (4*M)) inter_subset_left
      isCompact_Icc.measure_lt_top.ne).trans
    rw [Real.volume_real_Icc,max_le_iff]; constructor <;> linarith
  have up : (∫ t in H, e t) ≤ energy S T ν γ R u :=
    setIntegral_le_integral ei (ae_of_all _ fun _ => sq_nonneg _)
  have t := (mul_le_mul_of_nonneg_left bad (mul_pos (by norm_num) pc).le).trans b
  have lb : 2*c*(R^(-delta γ)/2) - 8*M*c^2 ≤ energy S T ν γ R u :=
    sub_le_iff_le_add'.mpr (t.trans (add_le_add (mul_le_mul_of_nonneg_right vol (sq_nonneg _)) up))
  apply le_trans _ (mul_le_mul_of_nonneg_left lb (by positivity))
  have pow : R^(2*delta γ) = (R^delta γ)^2 := by
    rw [mul_comm (2:ℝ),Real.rpow_mul pr.le,Real.rpow_two]
  apply le_of_eq
  unfold c
  rw [pow,Real.rpow_neg pr.le]
  field_simp
  ring

theorem locate (w : Weights T ν M γ R) (hu : u ∈ U)
    (low : (32*M*R^(2*delta γ))*energy S T ν γ R u < 1) :
    ∃ (a b : ℝ) (H : Set ℝ), 2*eta γ R ≤ b-a ∧ MeasurableSet H ∧ volume H ≠ ⊤ ∧
      volume.real H ≤ eta γ R*R^(-delta γ) ∧
      covers (next (↑S) (↑T) (1+u)) a b 0 (fine γ R) H := by
  let H := dark S T ν M γ R u
  have small := mt (p.energy_lower T ν u) low.not_ge
  have b := mt (p.large_missing (H := H) w u) small
  push Not at b
  obtain ⟨x,hx,y,hy,h⟩ := b
  let a := x-(1+u)*y-eta γ R
  let c := x-(1+u)*y+eta γ R
  refine ⟨a,c,H ∩ Icc a c,by unfold a c; linarith,(dark_ms S T ν M γ R u).inter measurableSet_Icc,
    measure_ne_top_of_subset inter_subset_left (dark_fin S T ν M γ R u),h.le,?_⟩
  intro t ht g
  have nz : mixture S T ν (fine γ R) u t ≠ 0 :=
    fun z => g ⟨⟨p.center_sub w hu hx hy ht,z⟩,ht⟩
  rw [add_zero]
  exact mix_cover nz

end Spacing

end Net
end FeedbackProof
end
