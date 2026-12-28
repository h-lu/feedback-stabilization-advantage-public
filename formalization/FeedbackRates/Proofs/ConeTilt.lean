module

public import FeedbackRates.Proofs.ConeCuts
public import FeedbackRates.Proofs.Dilation

/-!
# Tilting an irrational boundary selects a unique leading lattice point

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

variable {α β ε : ℝ}

theorem close_inside (a : 0 < α) (u : Irrational α) (e : 0 < ε) :
    ∃ i, insideCone α i ∧ wt α (-1) i < ε := by
  obtain ⟨j,k,_,g⟩ := dense_steps one_pos a (by simpa using u) (-ε/2-1)
    (half_pos e) 0
  rw [abs_lt] at g
  refine ⟨(k,j+1),⟨Nat.succ_pos _,?_⟩,?_⟩ <;> simp [wt_formula] <;> linarith

theorem lighter (a : 0 < α) (u : Irrational α) (e : 0 < ε) :
    ∃ β, Irrational β ∧ α < β ∧ β < α+ε ∧ ∃ i, insideCone α i ∧ wt β (-1) i < ε := by
  obtain ⟨i,h,t⟩ := close_inside a u e
  have m : Continuous (fun y => wt y (-1) i) := by simp only [wt_formula]; fun_prop
  have b := (m.tendsto α).eventually (gt_mem_nhds t)
  obtain ⟨δ,p,w⟩ := Metric.mem_nhds_iff.mp (b.and (gt_mem_nhds (show α < α+ε by linarith)))
  obtain ⟨β,v,l,r⟩ := exists_irrational_btwn (show α < α+δ by linarith)
  have c := w (show β ∈ Metric.ball α δ by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  exact ⟨β,v,l,c.2,i,h,c.1⟩

theorem weight_pos (g : α < β) (h : insideCone α i) :
    0 < wt β (-1) i := by
  rw [wt_formula]
  nlinarith [h.2,mul_le_mul_of_nonneg_left g.le (Nat.cast_nonneg (α := ℝ) i.1)]

theorem finite_prefix (a : 0 < α) (g : α < β) (ε : ℝ) :
    ∃ N : ℕ, ∀ i, insideCone α i → wt β (-1) i < ε → i ≤ (N,N) := by
  obtain ⟨M,t⟩ := exists_nat_gt (ε/(β-α))
  obtain ⟨K,h⟩ := exists_nat_gt (M*α)
  refine ⟨max M K,fun i u b => ?_⟩
  rw [wt_formula] at b
  have k : (i.1:ℝ) < M := lt_trans ((lt_div_iff₀ (sub_pos.mpr g)).mpr
    (by nlinarith [u.2])) t
  have j := u.2.trans ((mul_lt_mul_of_pos_right k a).trans h)
  exact ⟨(show i.1 < M by exact_mod_cast k).le.trans (le_max_left _ _),
    (show i.2 < K by exact_mod_cast j).le.trans (le_max_right _ _)⟩

theorem tilt (a : 0 < α) (u : Irrational α) (e : 0 < ε) :
    ∃ (β : ℝ) (i : Point) (N : ℕ), α < β ∧ β < α+ε ∧ 0 < wt β (-1) i ∧
      wt β (-1) i < ε ∧ ∀ n ≥ N, Initial (wt β (-1)) (sectionP α n) i := by
  obtain ⟨β,v,l,r,i,b,k⟩ := lighter a u e
  obtain ⟨N,s⟩ := finite_prefix a l ε
  obtain ⟨j,m,t⟩ := Finset.exists_min_image (points α N) (wt β (-1))
    ⟨i,mem_points.mpr ⟨s i b k,b⟩⟩
  have z := t i (mem_points.mpr ⟨s i b k,b⟩)
  refine ⟨β,j,N,l,r,weight_pos l (mem_points.mp m).2,z.trans_lt k,fun n hn => ?_⟩
  have p := mem_points.mp m
  refine ⟨section_mem.mpr (mem_points.mpr ⟨p.1.trans ⟨hn,hn⟩,p.2⟩),?_⟩
  intro y hy ne
  have q := (mem_points.mp (section_mem.mp hy)).2
  apply lt_of_not_ge
  intro yj
  have h := s y q (yj.trans_lt (z.trans_lt k))
  exact ne (wt_inj v (yj.antisymm (t y (mem_points.mpr ⟨h,q⟩))))

end Cone
end FeedbackProof
end
