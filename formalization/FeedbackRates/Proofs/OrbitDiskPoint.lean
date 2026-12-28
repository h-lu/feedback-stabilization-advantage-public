module

public import FeedbackRates.Proofs.OrbitDiskProduct

/-!
# A common point on a good disk and a conjugate large at that point

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}

open Cluster
variable {d a : ℝ}

theorem large_value {f : ℤ[X]} (u : 2 ≤ r) (h : Level.good r l x) (k : 0 < l.degree)
    (n : f ≠ 0) (b : (f.natDegree:ℝ) ≤ d*a)
    (y : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(overC f).eval z‖ ≤ exp (H*a)) (v : 0 < a) :
    ∃ z : ℂ, ‖z-x‖ ≤ exp (-Cluster.radius l) ∧
      exp (-(r*(l.degree*H + 2*l.height*d)*a)) ≤ ‖(overC f).eval z‖ := by
  obtain ⟨z,m,t⟩ := (isCompact_closedBall (x:ℂ) (exp (-Cluster.radius l))).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (Real.exp_pos _).le)
      (overC f).continuous.norm.continuousOn
  refine ⟨z,by simpa only [Metric.mem_closedBall,Complex.dist_eq] using m,?_⟩
  by_contra! e
  obtain ⟨w,p,j⟩ := exists_between e
  have i := lt_of_le_of_lt (norm_nonneg _) p
  have q := scaled (B:=-log w/a) u h k n b y (fun z' g => by
    rw [div_mul_cancel₀ _ v.ne',neg_neg,Real.exp_log i]
    exact (t (a:=z') (by simpa only [Metric.mem_closedBall,Complex.dist_eq] using g)).trans p.le) v
  rw [div_le_iff₀ v] at q
  have e' := (Real.log_lt_iff_lt_exp i).mpr j
  linarith only [q,e']

theorem some_factor [Fintype ι] [Nonempty ι] {v : ι → ℝ}
    (a : ∀ i, 0 ≤ v i) (h : exp (B * Fintype.card ι) ≤ ∏ i, v i) :
    ∃ i, exp B ≤ v i := by
  by_contra! c
  obtain ⟨i,_,j⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have u := h.trans (Finset.prod_le_prod₀ (fun i _ => a i) j)
  rw [mul_comm,Real.exp_nat_mul,Finset.prod_const,Finset.card_univ] at u
  exact u.not_gt (pow_lt_pow_left₀ (c i) (a i) Fintype.card_pos.ne')

theorem single (u : 2 ≤ r) (h : Level.good r l x) (k : 0 < l.degree)
    (a : entire p) (b : p ≠ 0) (f : (p.natDegree:ℝ) ≤ d)
    (j : ∀ g w, ‖w‖ ≤ 1 → ‖read g w p‖ ≤ exp H) :
    ∃ (g : G) (z : ℂ), ‖z-x‖ ≤ exp (-Cluster.radius l) ∧
      exp (-(r*(l.degree*H + 2*l.height*d))) ≤ ‖read g z p‖ := by
  obtain ⟨L,t,q⟩ := finite_orbit p
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H:=L)
  obtain ⟨F,n,d',e⟩ := descend a b q
  have v : (F.natDegree:ℝ) ≤ d * Fintype.card (G ⧸ L) := by
    exact ((Nat.cast_le (α:=ℝ)).mpr d').trans (by
      rw [Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right f (Nat.cast_nonneg _))
  have y (w : ℂ) (i : ‖w‖ ≤ 1) :
      ‖(overC F).eval w‖ ≤ exp (H * Fintype.card (G ⧸ L)) := by
    rw [read_orbit e w]
    exact prod_bound _ (fun _ => norm_nonneg _) (fun _ => j _ _ i)
  obtain ⟨w,t',l'⟩ := large_value u h k n v y (by positivity)
  rw [read_orbit e w,← neg_mul] at l'
  obtain ⟨i,h'⟩ := some_factor (fun _ => norm_nonneg _) l'
  exact ⟨i.out,w,t',h'⟩
end Kummer.OrbitDisk
end FeedbackProof
end
