module

public import FeedbackRates.Proofs.SixGapRelations

/-!
# Small collisions in one row give simultaneous integer relations in both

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

theorem two_radius (h : 1 ≤ N) : 2*radius N < exp (-(4*N)) := by
  rw [radius]
  have a : (1:ℝ) ≤ N := by exact_mod_cast h
  have b : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_lt_exp]
  nlinarith

theorem cost.gap (h : 1 ≤ N) (b : cost N x) (c : cost N y)
    (e : |x-y| ≤ 2*radius N) : x = y := by
  by_contra n
  obtain ⟨t,d,p,g,l,r⟩ := b
  obtain ⟨s,f,q,j,k,m⟩ := c
  have z : d*f ≤ exp (2*N) := by
    rw [two_mul,Real.exp_add]
    exact mul_le_mul g j q.le (by positivity)
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast h
  have u : Zval (d*f*exp x) := by rw [mul_comm d,mul_assoc]; exact k.mul r
  have v : Zval (d*f*exp y) := by rw [mul_assoc]; exact l.mul m
  have b := separated (mul_pos p q) z (by linarith [le_abs_self x] : x ≤ 2*N)
    (by linarith [le_abs_self y] : y ≤ 2*N) u v n
  rw [show 2*(2*(N:ℝ)) = 4*N by ring] at b
  exact (two_radius h).not_ge (b.trans e)

/-- Two distinct products agree in each row, with witnesses in an explicitly
bounded search box. -/
def ties (A M P : ℕ) (x y z u v w : ℝ) :=
  ∃ i j : Brick A M P, i ≠ j ∧ atIndex x y z i = atIndex x y z j ∧
      atIndex u v w i = atIndex u v w j

theorem agreement (a : 0 < A) (b : 0 < M) (c : 0 < P)
    (hx : x ≠ 0) (irr : Irrational α)
    (p : cost A x) (p' : cost A (α*x))
    (q : cost M y) (q' : cost M v)
    (r : cost P z) (r' : cost P w)
    (l : |v-α*y| ≤ margin A M P) (m : |w-α*z| ≤ margin A M P) :
    ties A M P x y z (α*x) v w := by
  obtain ⟨i,j,n,e⟩ := collision a b c hx irr p p' q q' r r' l m
  refine ⟨i,j,n,e,cost.gap (budget_pos a b c)
    (at_cost p' q' r' _) (at_cost p' q' r' _) ?_⟩
  have f := fun k => at_bound a b c k
    (u:=α*x) (x:=x) (by rw [sub_self,abs_zero]; exact (Real.exp_pos _).le) l m
  have d := f i
  rw [e] at d
  rw [two_mul]
  exact (abs_sub_le _ (α*atIndex x y z j) _).trans (add_le_add d (by
    rw [abs_sub_comm]; exact f j))

theorem gap (a : 0 < A) (b : 0 < M) (c : 0 < P)
    (h : LinearIndependent ℚ ![x,y,z]) (irr : Irrational α)
    (p : cost A x) (p' : cost A (α*x))
    (q : cost M y) (q' : cost M v)
    (r : cost P z) (r' : cost P w) :
    margin A M P < max |v-α*y| |w-α*z| := by
  by_contra! n
  obtain ⟨i,j,n,e⟩ := collision a b c (h.ne_zero 0) irr p p' q q' r r'
    (max_le_iff.mp n).1 (max_le_iff.mp n).2
  exact n (distinct h e)

end Torus.SixGap
end FeedbackProof
end
