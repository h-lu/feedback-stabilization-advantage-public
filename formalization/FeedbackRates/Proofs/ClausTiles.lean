module

public import FeedbackRates.Proofs.ClausWords

/-!
# The six polynomial coordinates and the sign test including both boundaries

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Claus
open Hist Pivot
variable (K : Kit k) (e : ℕ) (w : Word k)

def vec (x y : ℝ) : Vec 6 := ![x^2,x*y-y,x,y^2,y,1]
def lift (p q u v : ℝ) : Mat 6 :=
  !![p^2, 0, 2*p*u, 0, 0, u^2;
     0, p*q, p*v, 0, q*(p+u-1), (u-1)*v;
     0, 0, p, 0, 0, u;
     0, 0, 0, q^2, 2*q*v, v^2;
     0, 0, 0, 0, q, v;
     0, 0, 0, 0, 0, 1]

theorem lift_action (p q u v x y : ℝ) :
    (lift p q u v).mulVec (vec x y) = vec (p*x+u) (q*y+v) := by
  ext i
  fin_cases i <;> simp [lift,vec,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

def test (b a : ℝ) : Vec 6 :=
  ![1,-2/b,2*a/b,1/b^2,-2*(a+b)/b^2,(a^2-1/2)/b^2]

theorem evaluate {b : ℝ} (p : 0 < b) (a x y : ℝ) :
    dotProduct (test b a) (vec x y) = ((b*x-y+a)^2-1/2) / b^2 := by
  simp [test,vec,dotProduct,Fin.sum_univ_succ]
  field_simp
  ring

def R := (K.b:ℝ)
def p (i : Fin k) := R K ^ (K.x i).length
def q (i : Fin k) := R K ^ (K.y 0 i).length
def u (i : Fin k) := (digits K.b (K.x i):ℝ)
def v (i : Fin k) := (digits K.b (K.y 0 i):ℝ)
def tiles : Family k 6 := fun i => lift (p K i) (q K i) (u K i) (v K i)
def observe := test (R K ^2) (digits K.b [2,0])
def initial := vec 1 (number K e)

theorem big : 1 < R K := by unfold R; exact_mod_cast K.large
theorem pos : 0 < R K := zero_lt_one.trans (big K)

theorem action :
    (prod (tiles K) w).mulVec (initial K e) =
      vec (↑(numeral K.b (tape K.x w))) (↑(rightNum K e w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [initial,number,rightNum,show numeral K.b [] = 1 by simp [numeral,digits]]
  | append_singleton w i ih =>
    rw [prod_act,ih,prod_cons,prod_nil,Matrix.one_mul,tiles,lift_action,
      tape_append,rightNum,rightNum,tape_append,← List.append_assoc]
    simp only [tape_cons,tape_nil,List.append_nil,p,q,u,v,R]
    rw [numeral_append K.b (tape K.x w),numeral_append K.b (seed K e ++ tape (K.y 0) w)]
    push_cast
    rfl

def score := dotProduct (observe K) ((prod (tiles K) w).mulVec (initial K e))

theorem formula : score K e w =
    (((leftNum K w:ℝ)-rightNum K e w)^2-1/2)/(R K^2)^2 := by
  rw [score,action,observe,evaluate (pow_pos (pos K) _),leftNum,numeral_append]
  simp [R]
  ring

theorem negative (h : accepts K e w) : score K e w < 0 := by
  rw [formula,(same_iff K e w).mpr h,sub_self]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (pow_pos (pos K) _) _)

theorem positive (h : ¬ accepts K e w) : 0 < score K e w := by
  rw [formula]
  exact div_pos (by linarith [margin (mt (same_iff K e w).mp h)])
    (pow_pos (pow_pos (pos K) _) _)

theorem fixed_positive : 0 < score K e [K.r] :=
  positive K e _ fun h => exclude K e _ h (by simp)

end Claus
end FeedbackProof
end
