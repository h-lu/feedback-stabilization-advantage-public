module

public import FeedbackRates.Proofs.SixGapAligned

/-!
# Uniform isolation outside the plane of an exceptional logarithm ratio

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

def change (i j : ℕ) := (i:ℤ) - j

theorem ties.relation (e : ties A M P x y z u v w) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      (a:ℝ)*x + b*y + c*z = 0 ∧ (a:ℝ)*u + b*v + c*w = 0 := by
  obtain ⟨i,j,n,e,f⟩ := e
  refine ⟨change i.1.val j.1.val,change i.2.1.val j.2.1.val,change i.2.2.val j.2.2.val,
    ?_,?_,?_⟩
  · by_contra! r
    apply n
    obtain ⟨a,b,c⟩ := r
    simp [change,sub_eq_zero] at a b c
    exact Prod.ext (Fin.ext a) (Prod.ext (Fin.ext b) (Fin.ext c))
  · unfold atIndex at e
    simp only [change,Int.cast_sub,Int.cast_natCast]
    linarith
  unfold atIndex at f
  simp only [change,Int.cast_sub,Int.cast_natCast]
  linarith

theorem ties.reduce (n : x ≠ 0) (r : Irrational (y/x))
    (t : ties A M P x y z (α*x) v w) :
    ∃ a b : ℚ, z = a*x + b*y ∧ w = a*(α*x) + b*v := by
  obtain ⟨a,b,c,g,h,i⟩ := t.relation
  have u : c ≠ 0 := by
    rintro rfl
    have d : (b:ℝ)*y + a*x = 0 := by push_cast at h; linarith
    obtain ⟨e,j⟩ := nontrivial n r d
    simp [e,j] at g
  refine ⟨-(a:ℚ)/c,-(b:ℚ)/c,?_,?_⟩ <;> push_cast <;> field_simp <;> linarith

theorem isolated (a : 0 < A) (b : 0 < M) (c : 0 < P)
    (hx : x ≠ 0) (s : Irrational (y/x)) (irr : Irrational α)
    (p : cost A x) (p' : cost A (α*x))
    (q : cost M y) (q' : cost M (α*y))
    (r : cost P z) (r' : cost P w)
    (k : |w-α*z| ≤ margin A M P) :
    w = α*z ∧ ∃ a b : ℚ, z = a*x + b*y := by
  have d := agreement a b c hx irr p p' q q' r r'
    (by rw [sub_self,abs_zero]; exact (Real.exp_pos _).le) k
  obtain ⟨u,v,e,f⟩ := d.reduce hx s
  refine ⟨?_,u,v,e⟩
  rw [e,f]
  ring

theorem separation (a : 0 < A) (b : 0 < M) (c : 0 < P)
    (hx : x ≠ 0) (s : Irrational (y/x)) (irr : Irrational α)
    (p : cost A x) (p' : cost A (α*x))
    (q : cost M y) (q' : cost M (α*y))
    (r : cost P z) (r' : cost P w) (k : w ≠ α*z) :
    margin A M P < |w-α*z| :=
  lt_of_not_ge fun l => k (isolated a b c hx s irr p p' q q' r r' l).1

theorem saturated (a : 0 < A) (b : 0 < M) (c : 0 < P)
    (hx : x ≠ 0) (s : Irrational (y/x)) (irr : Irrational α)
    (p : cost A x) (p' : cost A (α*x))
    (q : cost M y) (q' : cost M (α*y))
    (r : cost P z) (r' : cost P w) :
    |w-α*z| ≤ margin A M P ↔
      ∃ a b : ℚ, z = a*x + b*y ∧ w = a*(α*x) + b*(α*y) := by
  constructor
  · intro h
    exact (agreement a b c hx irr p p' q q' r r'
      (by rw [sub_self,abs_zero]; exact (Real.exp_pos _).le) h).reduce hx s
  rintro ⟨u,v,d,e⟩
  rw [show w-α*z = 0 by rw [d,e]; ring,abs_zero]
  exact (Real.exp_pos _).le

end Torus.SixGap
end FeedbackProof
end
