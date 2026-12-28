module

public import FeedbackRates.Proofs.Contiguous

/-!
# An adjacent pair of active opposite slopes forces equality

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Strip
open Tri
variable {A : Family 2 d} {a b : Fin d} {p : ℝ}

theorem adjacent [NeZero d] (h : positiveTri A) (e : b.val = a.val+1)
    (o : optimum A p) (i : p ∈ Ioo (0:ℝ) 1)
    (ta : line A a p = roof A p) (tb : line A b p = roof A p)
    (k : (line A a 1 < line A a 0 ∧ line A b 0 < line A b 1) ∨
      (line A a 0 < line A a 1 ∧ line A b 1 < line A b 0)) : F A = L A := by
  let B := pick A (two a b)
  have pos : positiveTri B := (adj e).pos h
  have g : F B = L B := by
    apply (F_le_L _).antisymm (le_of_not_gt ?_)
    intro l
    obtain ⟨σ,_,_,j,t⟩ := (Line.test pos.2.1 pos.1).mp l
    have f : B (σ j) 1 0 = 0 := pos.1 _ _ _ (by decide)
    change (B (σ j)).det < 0 at t
    rw [Matrix.det_fin_two,f,mul_zero,sub_zero] at t
    exact t.not_ge (mul_pos (pos.2.2 _ _) (pos.2.2 _ _)).le
  have m := (recognize pos.2.1 pos.1 (a := 0) (b := 1) (by decide) i (ta.trans tb.symm) k
    (fun j h r => (by omega : False).elim)).2.2
  have z : Real.log (L B) = Real.log (L A) :=
    m.symm.trans (ta.trans (logL h.2.1 h.1 o))
  have y := Real.log_injOn_pos (Plane.regular_L pos.2.1) (Plane.regular_L h.2.1) z
  exact (F_le_L A).antisymm ((g.trans y).symm.trans_le ((adj e).rate h.1))

theorem far_apart [NeZero d] (h : positiveTri A) (g : F A < L A)
    (o : optimum A p) (i : p ∈ Ioo (0:ℝ) 1)
    (ta : line A a p = roof A p) (tb : line A b p = roof A p)
    (l : line A a 1 < line A a 0) (r : line A b 0 < line A b 1) :
    a.val+2 ≤ b.val ∨ b.val+2 ≤ a.val := by
  have v : a ≠ b := by rintro rfl; exact l.not_ge r.le
  have u (e : b.val = a.val+1) := g.ne (adjacent h e o i ta tb (Or.inl ⟨l,r⟩))
  have w (e : a.val = b.val+1) := g.ne (adjacent h e o i tb ta (Or.inr ⟨r,l⟩))
  change b.val ≠ a.val+1 at u
  change a.val ≠ b.val+1 at w
  omega

end Strip

namespace Three
open Tri
variable {A : Family 2 3} {p : ℝ}

theorem outer (h : positiveTri A) : positiveTri (exterior A) := by
  have t : upper (exterior A) := by
    intro i j k e
    rw [show j=1 by omega,show k=0 by omega]
    rfl
  have l (i j) : 0 < exterior A i j j := by
    fin_cases j
    · exact h.2.2 i 0
    exact h.2.2 i 2
  exact ⟨t,regular_diag t (fun i j => (l i j).ne'),l⟩

theorem ordered (h : positiveTri A) (c : critical A 0 2) :
    ∃ σ : Equiv.Perm (Fin 2), crossing (exterior (A ∘ σ)) := by
  obtain ⟨p,k⟩ := Couple.meet c
  have z := outer h
  have m : line (exterior A) 0 p = line (exterior A) 1 p := k.at_a.trans k.at_b.symm
  have u := k.opp
  simp only [Couple.slope,sub_pos,sub_neg] at u
  rcases u with ⟨l,r⟩|⟨l,r⟩
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have d : exterior (A ∘ σ) = duo (exterior A 1) (exterior A 0) := by
      ext1 i; fin_cases i <;> simp [exterior,duo,σ]
    change line (exterior A) 0 0 < line (exterior A) 0 1 at l
    change line (exterior A) 1 1 < line (exterior A) 1 0 at r
    refine ⟨σ,Line.cross_of_order (Line.rep_reg z.2.1 σ) (Line.rep_tri z.1 σ)
      (p := 1-p) ⟨by linarith [k.inter.2],by linarith [k.inter.1]⟩ ?_ ?_ ?_⟩ <;> rw [d]
    · simp [line,duo] at m ⊢; linarith
    · simpa [line_zero,line_one,duo] using l
    simpa [line_zero,line_one,duo] using r
  exact ⟨Equiv.refl _,Line.cross_of_order z.2.1 z.1 k.inter m l r⟩

theorem ends (h : positiveTri A) (g : F A < L A) : critical A 0 2 := by
  obtain ⟨p,o⟩ := exists_optimum h.2.1 h.1
  obtain ⟨i,_,k⟩ := Tri.strict h.2.1 h.1 g o
  obtain ⟨⟨a,e,l⟩,⟨b,f,u⟩⟩ := straddle o i k
  have t := Strip.far_apart h g o i e f l u
  have m : line A 1 p < roof A p := by
    apply (below _ _ _).lt_of_ne
    intro c
    rcases (k 1 c).lt_or_gt with y|y
    · have q := Strip.far_apart h g o i e c l y
      omega
    have q := Strip.far_apart h g o i c f y u
    omega
  rcases (show a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (recognize h.2.1 h.1 (a := 0) (b := 2) (by decide) i (e.trans f.symm)
      (Or.inl ⟨l,u⟩) (by intro j t s; rw [show j=1 by omega,e]; exact m)).1
  exact (recognize h.2.1 h.1 (a := 0) (b := 2) (by decide) i (f.trans e.symm)
    (Or.inr ⟨u,l⟩) (by intro j t s; rw [show j=1 by omega,f]; exact m)).1

end Three
end FeedbackProof
end
