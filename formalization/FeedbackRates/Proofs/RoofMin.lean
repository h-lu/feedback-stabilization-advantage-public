module

public import FeedbackRates.Proofs.TriPair

/-!
# Critical lines and uniqueness of the minimizing frequency

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Tri
open Real (exp log)
variable {A : Family m d} {B : Family 2 d} {p q x t s u : ℝ} {a b j : Fin d} {w v : Word m}

theorem increasing (z : line B j 0 < line B j 1) : StrictMono (line B j) := by
  intro p q pq
  rw [aff B j p,aff B j q]
  linarith [mul_pos (sub_pos.mpr pq) (sub_pos.mpr z)]

theorem decreasing (z : line B j 1 < line B j 0) : StrictAnti (line B j) := by
  intro p q pq
  rw [aff B j p,aff B j q]
  linarith [mul_pos (sub_pos.mpr pq) (sub_pos.mpr z)]

theorem steep (p0 : 0 < p) (l : line B j p ≤ line B j 0) (b : line B j 0 ≠ line B j 1) :
    line B j 1 < line B j 0 :=
  (b.lt_or_gt.resolve_left fun h => l.not_gt (increasing h p0))

theorem rising (p1 : p < 1) (l : line B j p ≤ line B j 1) (b : line B j 0 ≠ line B j 1) :
    line B j 0 < line B j 1 :=
  (b.lt_or_gt.resolve_right fun h => l.not_gt (decreasing h p1))

variable [NeZero d]

theorem supporting (o : optimum B p) (i : q ∈ Icc (0:ℝ) 1) :
    ∃ j, line B j p = roof B p ∧ roof B p ≤ line B j q := by
  by_contra! z
  have eventually (j : Fin d) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), line B j ((1-t)*p+t*q) < roof B p := by
    rcases (below B p j).eq_or_lt with e|l
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mix,e]
      linarith [mul_pos (show 0 < t from ht) (sub_pos.mpr (z j e))]
    have c : Continuous (fun t : ℝ => line B j ((1-t)*p+t*q)) := by
      exact (line_cont B j).comp (by fun_prop)
    exact ((c.tendsto 0).eventually (gt_mem_nhds
      (show line B j ((1-0)*p+0*q) < roof B p by simpa))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,u,v⟩ := ((eventually_all.mpr eventually).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one))).exists
  obtain ⟨j,e⟩ := active B ((1-t)*p+t*q)
  exact (u j).not_ge (e.ge.trans' (o.2 _ (mixed o.1 i v.1.le v.2.le)))

theorem straddle (o : optimum B p) (i : p ∈ Ioo (0:ℝ) 1)
    (h : ∀ j, line B j p = roof B p → line B j 0 ≠ line B j 1) :
    (∃ j, line B j p = roof B p ∧ line B j 1 < line B j 0) ∧
    (∃ j, line B j p = roof B p ∧ line B j 0 < line B j 1) := by
  obtain ⟨a,e,l⟩ := supporting o (left_mem_Icc.mpr zero_le_one)
  obtain ⟨b,f,u⟩ := supporting o (right_mem_Icc.mpr zero_le_one)
  exact ⟨⟨a,e,steep i.1 (e.le.trans l) (h _ e)⟩,
    ⟨b,f,rising i.2 (f.le.trans u) (h _ f)⟩⟩

omit [NeZero d] in
theorem sharp (e : line B a p = roof B p) (f : line B b p = roof B p)
    (l : line B a 1 < line B a 0) (u : line B b 0 < line B b 1)
    (ne : q ≠ p) : roof B p < roof B q := by
  rcases ne.lt_or_gt with lt|lt
  · rw [← e]
    exact (decreasing l lt).trans_le (below _ _ _)
  rw [← f]
  exact (increasing u lt).trans_le (below _ _ _)

theorem strict (r : regular B) (h : upper B) (g : F B < L B) (o : optimum B p) :
    p ∈ Ioo (0:ℝ) 1 ∧ (∀ q, optimum B q → q = p) ∧
    ∀ j, line B j p = roof B p → line B j 0 ≠ line B j 1 := by
  have b (j : Fin d) : min (line B j 0) (line B j 1) < roof B p := by
    rw [logL r h o]
    exact (logF r h j).trans_lt (Real.log_lt_log (Plane.regular_F r) g)
  have i : p ∈ Ioo (0:ℝ) 1 := by
    constructor
    · apply o.1.1.lt_of_ne
      rintro rfl
      obtain ⟨a,e,l⟩ := supporting o (right_mem_Icc.mpr zero_le_one)
      exact (b a).not_ge (le_min e.ge l)
    apply o.1.2.lt_of_ne
    rintro rfl
    obtain ⟨a,e,l⟩ := supporting o (left_mem_Icc.mpr zero_le_one)
    exact (b a).not_ge (le_min l e.ge)
  have ne (j) (e : line B j p = roof B p) (v : line B j 0 = line B j 1) : False := by
    have t := b j
    rw [← e,aff B j p,v,min_self] at t
    linarith
  obtain ⟨⟨a,e,l⟩,⟨b,f,u⟩⟩ := straddle o i ne
  exact ⟨i,fun q z => by_contra fun neq => (sharp e f l u neq).not_ge (z.2 p o.1),ne⟩

end Tri
end FeedbackProof
end
