module

public import FeedbackRates.Proofs.GridHardness

/-!
# Two possible rate values with either rate specified

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

open Eff Bundle

variable {c : ℚ} {D : Input → Prop} {z : Input}

theorem constants (hm : 2 ≤ m) (a : admissible m c) :
    0 < c ∧ 1 < 1/c ∧ 1/c < m ∧ levelCount c 1 (1/c) 1 := by
  have pm : 0 < (m:ℚ) := by exact_mod_cast (by omega : 0 < m)
  have pc := (one_div_pos.mpr pm).trans a.1
  have q : 1 < 1/c := (lt_div_iff₀ pc).mpr (by simpa using a.2)
  have e : c * (1/c) = 1 := by field_simp
  refine ⟨pc,q,(one_div_lt pm pc).mp a.1,?_,?_⟩
  · rw [pow_one,e]
  rw [pow_succ,pow_one,← mul_assoc,e,one_mul]
  exact q

theorem at_zero (pc : 0 < c) (r : respond c (1/c) 1 0 z) :
    F (read z) = 1 ∧ L (read z) = 1 := by
  simpa [respond,pc.ne'] using r

theorem at_one (pc : 0 < c) (r : respond c (1/c) 1 1 z) :
    F (read z) = c ∧ L (read z) = 1 := by
  simpa [respond,pc.ne'] using r

theorem at_two (r : respond c (1/c) 1 2 z) :
    F (read z) = c ∧ L (read z) = c := by simpa [respond] using r

theorem below (a b : ℕ) : REPred (fun _ : ℕ => a < b) :=
  (natLt (Computable.const a) (Computable.const b)).to_re

theorem first_drop (pc : 0 < c) (u : c < 1) (h : Sim D c (1/c) 1) :
    hard REPred (fun z => D z ∧ L (read z) = 1) strict := by
  intro S r
  obtain ⟨f,b,g⟩ := h (fun j x => j.val < 1 ∧ S x) (fun _ => re_inter (below _ _) r)
  refine ⟨f,b,fun x => ?_⟩
  by_cases a : S x
  · obtain ⟨e,l⟩ := g x 1 (by decide) (by simp [a])
    obtain ⟨s,t⟩ := at_one pc l
    exact ⟨⟨e,t⟩,iff_of_true a (by rw [strict,s,t]; exact_mod_cast u)⟩
  obtain ⟨e,l⟩ := g x 0 (by decide) (by simp [a])
  obtain ⟨s,t⟩ := at_zero pc l
  exact ⟨⟨e,t⟩,iff_of_false a (by simp [strict,s,t])⟩

theorem second_drop (pc : 0 < c) (u : c < 1) (h : Sim D c (1/c) 1) :
    hard REPred (fun z => D z ∧ F (read z) = c) equal := by
  intro S r
  obtain ⟨f,b,g⟩ := h (fun j x => j.val < 1 ∨ j.val < 2 ∧ S x)
    (fun _ => re_union (below _ _) (re_inter (below _ _) r))
  refine ⟨f,b,fun x => ?_⟩
  by_cases a : S x
  · obtain ⟨e,l⟩ := g x 2 (by decide) (by intro j;simp [a];omega)
    obtain ⟨s,t⟩ := at_two l
    exact ⟨⟨e,s⟩,iff_of_true a (s.trans t.symm)⟩
  obtain ⟨e,l⟩ := g x 1 (by decide) (by simp [a])
  obtain ⟨s,t⟩ := at_one pc l
  exact ⟨⟨e,s⟩,iff_of_false a (by rw [equal,s,t];exact (show (c:ℝ) < 1 by exact_mod_cast u).ne)⟩

theorem on_grid (pc : 0 < c) {A : Family m d} {i : Fin m}
    (h : gridSlice A i c 1 (1/c) 1 z) : twoValues m c z ∧ z.2.1 = d := by
  have a {x : ℝ} (l : ∃ s ≤ 1, x = ↑(c*(1/c)^s : ℚ)) : x = c ∨ x = 1 := by
    obtain ⟨s,h,rfl⟩ := l
    interval_cases s <;> simp [pc.ne']
  exact ⟨⟨h.1.1,h.1.2.1,a h.2.2.2.1,a h.2.2.2.2⟩,h.2.1.2.2⟩

theorem two_separated (pc : 0 < c) (u : c < 1) (h : twoValues m c z) :
    separated m c 1 (1/c) z := by
  have p : (c:ℝ) < 1 := by exact_mod_cast u
  obtain ⟨v,n,a,b⟩ := h
  have : NeZero z.1 := ⟨v.1.ne'⟩
  have : NeZero z.2.1 := ⟨v.2.1.ne'⟩
  have f : F (read z) ≤ L (read z) := F_le_L _
  have e : (1/(c:ℝ)) * c = 1 := by field_simp
  refine ⟨v,n,?_,f,?_,?_⟩
  · exact a.elim (fun h => h.ge) (fun h => h.symm ▸ p.le)
  · rw [Rat.cast_one]
    exact b.elim (fun h => h.trans_le p.le) (fun h => h.le)
  rcases a with a|a <;> rcases b with b|b <;> rw [equal,a,b] <;> push_cast <;> first
    | exact Or.inl rfl
    | exact Or.inr e.le
    | linarith

end Stack
end FeedbackProof
end
