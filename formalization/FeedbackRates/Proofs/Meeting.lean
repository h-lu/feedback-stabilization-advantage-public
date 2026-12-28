module

public import FeedbackRates.Proofs.Dominant
public import FeedbackRates.Proofs.BalanceInterval

/-!
# Two opposite slopes at the critical frequency

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

def slope (A : Family 2 d) (j : Fin d) := line A j 1 - line A j 0

structure Meet (A : Family 2 d) (a b : Fin d) (p : ℝ) : Prop where
  reg : regular A
  tri : upper A
  lt : a < b
  inter : p ∈ Ioo (0:ℝ) 1
  opt : optimum A p
  at_a : line A a p = roof A p
  at_b : line A b p = roof A p
  other : ∀ j, j ≠ a → j ≠ b → line A j p < roof A p
  opp : (0 < slope A a ∧ slope A b < 0) ∨ (slope A a < 0 ∧ 0 < slope A b)

theorem meet [NeZero d] (z : critical A a b) : ∃ p, Meet A a b p := by
  obtain ⟨r,h,ab,p,i,o,_,u,v,l,k,s⟩ := z
  have act (j) (e : line A j p = roof A p) : j = a ∨ j = b := by
    by_contra! ne
    exact (s j ne.1 ne.2).ne e
  obtain ⟨⟨j,x,y⟩,⟨j',x',y'⟩⟩ := straddle o i (fun j e => by
    rcases act j e with f|f
    · exact f.symm ▸ u
    exact f.symm ▸ v)
  refine ⟨p,r,h,ab,i,o,l,k,s,?_⟩
  unfold slope
  rcases act j x with rfl|rfl <;> rcases act j' x' with rfl|rfl <;> simp_all only [sub_pos,sub_neg] <;> grind

theorem increment (A : Family 2 d) (j : Fin d) (q p : ℝ) :
    line A j q = line A j p + (q-p)*slope A j := by
  unfold slope line
  ring

theorem word_of_rat {r : ℚ} (i : (r:ℝ) ∈ Ioo (0:ℝ) 1) :
    ∃ w : Word 2, w ≠ [] ∧ frequency w = r := by
  have d := r.den_pos
  have pd : 0 < (r.den : ℝ) := by exact_mod_cast d
  have pn := (Rat.num_pos.mpr (Rat.cast_pos.mp i.1)).le
  have e : (r:ℝ) = r.num.natAbs / (r.den:ℝ) := by
    rw [Rat.cast_def,← Int.cast_natCast r.num.natAbs,Int.natAbs_of_nonneg pn]
  have l : r.num.natAbs ≤ r.den := by
    have z := i.2
    rw [e,div_lt_one pd] at z
    exact_mod_cast z.le
  let w : Word 2 := List.replicate r.num.natAbs 1 ++ List.replicate (r.den-r.num.natAbs) 0
  have a : w.length = r.den := by simp [w,Nat.add_sub_of_le l]
  refine ⟨w,List.length_pos_iff.mp (a.symm ▸ d),?_⟩
  rw [frequency,a,e]
  simp [w,List.count_replicate]

namespace Meet
variable (c : Meet A a b p)
include c

theorem slopes : slope A a ≠ slope A b := by
  rcases c.opp with i|i <;> linarith

theorem compare (q : ℝ) :
    line A a q - line A b q = (q-p)*(slope A a - slope A b) := by
  rw [increment A a q p,increment A b q p,c.at_a,c.at_b]; ring

theorem dense_side {s : ℝ} (nz : s ≠ 0) :
    ∃ w : Word 2, w ≠ [] ∧ dominant A a b w ∧ 0 < (frequency w - p)*s := by
  have step (j : Fin d) : ∀ᶠ q in 𝓝 p, j ≠ a → j ≠ b →
      line A j q < line A a q ∧ line A j q < line A b q := by
    by_cases m : j = a ∨ j = b
    · exact Eventually.of_forall fun _ x y => False.elim (m.elim x y)
    push Not at m
    have e := c.other j m.1 m.2
    have u := (line_cont A j).continuousAt (x := p)
    filter_upwards [u.eventually_lt (line_cont A a).continuousAt (by rwa [c.at_a]),
      u.eventually_lt (line_cont A b).continuousAt (by rwa [c.at_b])] with q h k
    exact fun _ _ => ⟨h,k⟩
  have n : ∀ᶠ q in 𝓝 p, q ∈ Ioo (0:ℝ) 1 ∧ ∀ j, j ≠ a → j ≠ b →
      line A j q < line A a q ∧ line A j q < line A b q :=
    Eventually.and (isOpen_Ioo.mem_nhds c.inter) (eventually_all.mpr step)
  have t : ∃ q : ℚ, (q:ℝ) ∈ Ioo (0:ℝ) 1 ∧ (∀ j, j ≠ a → j ≠ b →
      line A j q < line A a q ∧ line A j q < line A b q) ∧ 0 < ((q:ℝ)-p)*s := by
    obtain ⟨l,u,i,v⟩ := mem_nhds_iff_exists_Ioo_subset.mp n
    rcases nz.lt_or_gt with h|h
    · obtain ⟨r,a,b⟩ := exists_rat_btwn i.1
      have e := v ⟨a,b.trans i.2⟩
      exact ⟨r,e.1,e.2,mul_pos_of_neg_of_neg (sub_neg.mpr b) h⟩
    obtain ⟨r,a,b⟩ := exists_rat_btwn i.2
    have e := v ⟨i.1.trans a,b⟩
    exact ⟨r,e.1,e.2,mul_pos (sub_pos.mpr a) h⟩
  obtain ⟨r,i,t,z⟩ := t
  obtain ⟨w,n,e⟩ := word_of_rat i
  rw [← e] at t z
  refine ⟨w,n,fun j l u => ?_,z⟩
  simp only [two_exp c.reg c.tri n,lt_min_iff,Real.exp_lt_exp,
    mul_lt_mul_iff_left₀ (Plane.length_pos n)]
  exact t _ l u

end Meet

end Couple
end FeedbackProof
end
