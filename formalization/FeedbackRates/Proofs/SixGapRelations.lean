module

public import FeedbackRates.Proofs.SixGapBrick

/-!
# A finite witness to dependence in any very accurate three-column fit

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

variable {A M P : ℕ} {w : ℝ}

theorem at_bound (a : 0 < A) (b : 0 < M) (c : 0 < P) (i : Brick A M P)
    (k : |u-α*x| ≤ margin A M P) (l : |v-α*y| ≤ margin A M P)
    (m : |w-α*z| ≤ margin A M P) :
    |atIndex u v w i - α*atIndex x y z i| ≤ radius (budget A M P) := by
  have t := plus_bound (plus_bound (scale_bound k i.1.val) (scale_bound l i.2.1.val))
    (scale_bound m i.2.2.val)
  rw [← add_mul,← add_mul,margin_eq] at t
  have e := Nat.cast_le (α:=ℝ) |>.mpr (small_indices a b c i)
  push_cast at e
  exact t.trans ((mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans (absorb _))

theorem base (a : 0 < A) (b : 0 < M) (c : 0 < P) :
    ∃ i : Brick A M P, ∀ x y z, atIndex x y z i = x := by
  refine ⟨(⟨1,side_two b c⟩,⟨0,by have := side_two a c; omega⟩,
    ⟨0,by have := side_two a b; omega⟩),?_⟩
  simp [atIndex]

theorem origin (a : 0 < A) (b : 0 < M) (c : 0 < P) :
    ∃ i : Brick A M P, ∀ x y z, atIndex x y z i = 0 := by
  refine ⟨(⟨0,by have := side_two b c; omega⟩,⟨0,by have := side_two a c; omega⟩,
    ⟨0,by have := side_two a b; omega⟩),?_⟩
  simp [atIndex]

theorem collision (a : 0 < A) (b : 0 < M) (c : 0 < P)
    (hx : x ≠ 0) (irr : Irrational α)
    (p : cost A x) (p' : cost A (α*x))
    (q : cost M y) (q' : cost M v)
    (r : cost P z) (r' : cost P w)
    (l : |v-α*y| ≤ margin A M P) (m : |w-α*z| ≤ margin A M P) :
    ∃ i j : Brick A M P, i ≠ j ∧ atIndex x y z i = atIndex x y z j := by
  by_contra! no
  have e : Function.Injective (fun i : Brick A M P => atIndex x y z i) :=
    fun i j k => by_contra fun n => no i j n k
  obtain ⟨i,hi⟩ := origin a b c
  obtain ⟨j,hj⟩ := base a b c
  apply (excess a b c).not_ge
  apply population (t:=fun i => atIndex (α*x) v w i) (budget_pos a b c) e
    ⟨i,hi _ _ _,hi _ _ _⟩ ⟨j,by simpa only [hj],by simp only [hj]⟩ irr
    (at_cost p q r) (at_cost p' q' r')
  exact fun k => at_bound a b c k (by rw [sub_self,abs_zero]; exact (Real.exp_pos _).le) l m

theorem distinct (ind : LinearIndependent ℚ ![x,y,z]) :
    Function.Injective (fun i : Brick A M P => atIndex x y z i) := by
  intro i j k
  have h := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr ind
  let a : Fin 3 → ℤ := ![(i.1.val:ℤ) - j.1.val,(i.2.1.val:ℤ) - j.2.1.val,
    (i.2.2.val:ℤ) - j.2.2.val]
  have e : ∑ l, a l • ![x,y,z] l = 0 := by
    simp [a,Fin.sum_univ_three,zsmul_eq_mul]
    unfold atIndex at k
    linarith
  have r := Fintype.linearIndependent_iff.mp h a e
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast sub_eq_zero.mp (r 0 : (i.1.val:ℤ) - j.1.val = 0)
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast sub_eq_zero.mp (r 1 : (i.2.1.val:ℤ) - j.2.1.val = 0)
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp (r 2 : (i.2.2.val:ℤ) - j.2.2.val = 0)

end Torus.SixGap
end FeedbackProof
end
