module

public import FeedbackRates.Proofs.Critical
public import FeedbackRates.Proofs.Commuting
public import FeedbackRates.Proofs.Cone

/-!
# Ordering the two modes at an interior minimum

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Line
open Real (exp log)
open Tri
variable {A : Family m 2} {B : Family 2 2} {P Q : Mat 2} {i j : Fin m}
  {p q x y t s u v : ℝ} {r : Fin 2 → Vec k}

theorem reindex {A : Family 2 d} [NeZero d] (σ : Equiv.Perm (Fin 2)) :
    F (A ∘ σ) = F A ∧ L (A ∘ σ) = L A := by
  have l : Set.range (A ∘ σ) ⊆ Set.range A := by rintro _ ⟨i,rfl⟩; exact ⟨σ i,rfl⟩
  have b : Set.range A ⊆ Set.range (A ∘ σ) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨σ.symm i,by simp⟩
  exact ⟨(range_bound b).1.antisymm (range_bound l).1,(range_bound b).2.antisymm (range_bound l).2⟩

theorem rep_reg (g : regular B) (σ : Equiv.Perm (Fin 2)) : regular (B ∘ σ) :=
  fun i => g (σ i)
theorem rep_tri (h : upper B) (σ : Equiv.Perm (Fin 2)) : upper (B ∘ σ) :=
  fun i => h (σ i)

theorem cross_iff (g : regular B) (h : upper B) :
    crossing B ↔
    (line B 0 1 < line B 0 0 ∧ line B 1 0 < line B 0 0) ∧
    (line B 1 0 < line B 1 1 ∧ line B 0 1 < line B 1 1) := by
  simp only [crossing,gt_iff_lt,max_lt_iff,line_one,line_zero,
    Real.log_lt_log_iff (abs_pos' g h _ _) (abs_pos' g h _ _)]

def X (B : Family 2 2) := log |B 0 0 0 / B 0 1 1|
def Y (B : Family 2 2) := log |B 1 1 1 / B 1 0 0|

theorem xy (g : regular B) (h : upper B) :
    X B = line B 0 0 - line B 1 0 ∧ Y B = line B 1 1 - line B 0 1 := by
  simp only [X,Y,line_zero,line_one,abs_div,Real.log_div (abs_pos' g h _ _).ne'
    (abs_pos' g h _ _).ne',and_self]

theorem xy_pos (g : regular B) (h : upper B) (c : crossing B) : 0 < X B ∧ 0 < Y B := by
  rw [(xy g h).1,(xy g h).2]
  exact ⟨sub_pos.mpr ((cross_iff g h).mp c).1.2,sub_pos.mpr ((cross_iff g h).mp c).2.2⟩

theorem diff (g : regular B) (h : upper B) (p : ℝ) :
    line B 0 p - line B 1 p = (1-p)*X B - p*Y B := by
  rw [(xy g h).1,(xy g h).2,aff B 0 p,aff B 1 p]
  ring

theorem critical_cross (g : regular B) (h : upper B) (c : crossing B) : critical B 0 1 := by
  obtain ⟨p,q⟩ := xy_pos g h c
  have a := (cross_iff g h).mp c
  have b := add_pos p q
  refine (recognize g h (a := 0) (b := 1) (by decide)
    (p := X B / (X B+Y B))
    ⟨div_pos p b,(div_lt_one b).mpr (lt_add_of_pos_right _ q)⟩ ?_
    (Or.inl ⟨a.1.1,a.2.1⟩) ?_).1
  · rw [← sub_eq_zero,diff g h]
    field_simp
    ring
  intro i n e
  exfalso
  fin_cases i <;> contradiction

theorem cross_of_order (g : regular B) (h : upper B) (i : p ∈ Ioo (0:ℝ) 1)
    (e : line B 0 p = line B 1 p)
    (l : line B 0 1 < line B 0 0) (u : line B 1 0 < line B 1 1) : crossing B := by
  rw [cross_iff g h]
  exact ⟨⟨l,(increasing u i.1).trans (e.symm.trans_lt (decreasing l i.1))⟩,
    u,(decreasing l i.2).trans (e.trans_lt (increasing u i.2))⟩

theorem order (g : regular B) (h : upper B) (l : F B < L B) :
    ∃ σ : Equiv.Perm (Fin 2), crossing (B ∘ σ) := by
  obtain ⟨p,o⟩ := exists_optimum g h
  obtain ⟨i,_,k⟩ := Tri.strict g h l o
  obtain ⟨⟨a,e,u⟩,⟨b,f,v⟩⟩ := straddle o i k
  have z : a ≠ b := by rintro rfl; exact u.not_ge v.le
  have q := e.trans f.symm
  fin_cases a <;> fin_cases b
  · contradiction
  · exact ⟨Equiv.refl _,cross_of_order g h i q u v⟩
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have y := cross_of_order (B := duo (B 1) (B 0))
      (by intro j; fin_cases j; exact g 1; exact g 0)
      (by intro j; fin_cases j; exact h 1; exact h 0)
      (p := 1-p) ⟨by linarith [i.2],by linarith [i.1]⟩
    have eq : B ∘ σ = duo (B 1) (B 0) := by
      ext1 j; fin_cases j <;> simp [σ,duo]
    refine ⟨σ,?_⟩
    rw [eq]
    apply y
    · simp [line,duo] at q ⊢
      linarith
    · simpa [line_one,line_zero,duo] using v
    simpa [line_one,line_zero,duo] using u
  contradiction

end Line
end FeedbackProof
end
