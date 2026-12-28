module

public import FeedbackRates.Proofs.ConeTilt

/-!
# No polynomial relation on the irrational lattice series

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

variable {P : Pattern D} {α ε : ℝ}

def cost (b : ℝ × ℝ) (t : Slot D) := wt b.1 (-1) (xy t.1) + t.2.val * b.2

theorem first_slot (h : P ≠ 0) (α : ℝ) :
    ∃ t, P t ≠ 0 ∧ ∀ u, P u ≠ 0 → u ≠ t →
      (wt α (-1) (xy t.1) < wt α (-1) (xy u.1) ∨
       wt α (-1) (xy t.1) = wt α (-1) (xy u.1) ∧ t.2 ≤ u.2) := by
  classical
  let f (t : Slot D) := wt α (-1) (xy t.1)
  let S := Finset.univ.filter fun t => P t ≠ 0
  have m : S.Nonempty := by
    obtain ⟨i,b⟩ := Function.ne_iff.mp h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
  obtain ⟨i,b,c⟩ := S.exists_min_image f m
  obtain ⟨t,v,w⟩ := (S.filter (fun u => f u = f i)).exists_min_image Prod.snd
    ⟨i,Finset.mem_filter.mpr ⟨b,rfl⟩⟩
  obtain ⟨g,e⟩ := Finset.mem_filter.mp v
  refine ⟨t,(Finset.mem_filter.mp g).2,fun u p _ => ?_⟩
  have l : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩
  rcases (e.trans_le (c u l)).lt_or_eq with t'|t'
  · exact Or.inl t'
  exact Or.inr ⟨t',w u (Finset.mem_filter.mpr ⟨l,t'.symm.trans e⟩)⟩

theorem perturb (h : P ≠ 0) (v : Irrational α) :
    ∃ (t : Slot D) (ε : ℝ), P t ≠ 0 ∧ 0 < ε ∧ ∀ β z : ℝ,
      α < β → β < α+ε → 0 < z → z < ε →
      ∀ u, P u ≠ 0 → u ≠ t → cost (β,z) t < cost (β,z) u := by
  obtain ⟨t,m,k⟩ := first_slot h α
  have lim (u : Slot D) : Continuous (fun b => cost b u) := by
    simp only [cost,wt_formula]; fun_prop
  have b : ∀ᶠ w in 𝓝 (α,(0:ℝ)), ∀ u, P u ≠ 0 → u ≠ t → 0 < w.2 → cost w t < cost w u := by
    apply eventually_all.mpr
    intro u
    by_cases g : P u ≠ 0 ∧ u ≠ t
    · rcases k u g.1 g.2 with l|⟨e,f⟩
      · have r : cost (α,0) t < cost (α,0) u := by simpa [cost] using l
        filter_upwards [((lim t).continuousAt.eventually_lt (lim u).continuousAt r)] with w hw
        exact fun _ _ _ => hw
      have n := xy_inj (wt_inj v e)
      have y : t.2 < u.2 := f.lt_of_ne (fun q => g.2 (Prod.ext n q).symm)
      filter_upwards with w
      intro _ _ z
      simp only [cost,n,add_lt_add_iff_left]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr y) z
    filter_upwards with w
    exact fun i j => (g ⟨i,j⟩).elim
  obtain ⟨ε,e,q⟩ := Metric.mem_nhds_iff.mp b
  refine ⟨t,ε,m,e,fun β z i j l r u p w => q ?_ u p w l⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  dsimp only
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;> linarith

theorem never_zero (a : 0 < α) (u : Irrational α) (h : P ≠ 0) :
    ∃ i : Point, ∃ N, ∀ n ≥ N, (expand P (sectionP α n)).coeff i ≠ 0 := by
  obtain ⟨t,ε,m,e,b⟩ := perturb h u
  obtain ⟨β,i,N,l,r,j,k,g⟩ := tilt a u e
  let w := wt β (-1)
  let pos (s : Slot D) := xy s.1 + s.2.val • i
  have key (s : Slot D) : w (pos s) = cost (β,w i) s := by
    rw [show pos s = _ from rfl,map_add,map_nsmul,nsmul_eq_mul]
    rfl
  refine ⟨pos t,N,fun n hn => ?_⟩
  let f (s : Slot D) := single (xy s.1) (P s) * sectionP α n ^ s.2.val
  have z (s) (p : P s ≠ 0) : Initial w (f s) (pos s) := (init_atom p w _).mul ((g n hn).pow _)
  have c : Initial w (expand P (sectionP α n)) (pos t) := by
    apply init_sum Finset.univ f (Finset.mem_univ _) (z t m)
    intro s _ st y hy
    have p : P s ≠ 0 := by
      intro eq
      simp [f,eq] at hy
    apply lt_of_lt_of_le _ ((z s p).le hy)
    rw [key,key]
    exact b β _ l r j k s p st
  exact Finsupp.mem_support_iff.mp c.mem

end Cone
end FeedbackProof
end
