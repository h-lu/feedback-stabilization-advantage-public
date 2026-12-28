module

public import FeedbackRates.Proofs.ResetTile
public import FeedbackRates.Proofs.Words

/-!
# The scalar test is an integer difference of the two numerals

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

namespace Kit
variable (K : Kit k)

def u : Vec 3 := ![1, ↑(numeral K.b [2,1]), 1]
def v : Vec 3 := ![(K.b : ℝ)^2, -1, ↑(digits K.b [2,0])]
def M (e : ℕ) := tileMatrices K.b 2 0 K.r K.x (K.y e)
def slot : Slot k 3 := (K.r,1,2)

theorem last (e : ℕ) (i : Fin k) (x : Vec 3) : (K.M e i).mulVec x 2 = x 2 := by
  simp [M,tileMatrices,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem coding (e : ℕ) (w : Word k) :
    (prod (K.M e) w).mulVec K.u =
      ![↑(numeral K.b (tape K.x w)), ↑(numeral K.b (K.reset e w)), 1] := by
  induction w using List.reverseRecOn with
  | nil => simp [u,show numeral K.b [] = 1 by simp [numeral,digits]]
  | append_singleton w i ih =>
    rw [prod_act,ih,tape_append,reset_last]
    simp only [prod_cons,prod_nil,Matrix.one_mul,tape_cons,tape_nil,List.append_nil,
      numeral_append K.b (tape K.x w)]
    by_cases h : i = K.r <;> ext j <;> fin_cases j <;>
      simp [M,tileMatrices,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h,
        numeral_append K.b (K.reset e w)]

def score (e : ℕ) (w : Word k) := dotProduct K.v ((prod (K.M e) w).mulVec K.u)

theorem difference (e : ℕ) (w : Word k) :
    K.score e w = ↑(numeral K.b (tape K.x w ++ [2,0])) - (numeral K.b (K.reset e w) : ℝ) := by
  rw [score,coding,numeral_append]
  simp [v,dotProduct,Fin.sum_univ_succ]
  ring

theorem score_int (e : ℕ) (w : Word k) : ∃ z : ℤ, K.score e w = z := by
  exact ⟨(numeral K.b (tape K.x w ++ [2,0]) : ℤ) - numeral K.b (K.reset e w),
    by simp [difference]⟩

theorem score_zero (e : ℕ) (w : Word k) : K.score e w = 0 ↔ w ∈ K.sol e := by
  rw [difference,sub_eq_zero,Nat.cast_inj,← reset_iff]
  exact ⟨recover K.large (by simp [K.tfits,K.base,show 0 < K.b from by have := K.base;omega])
    (K.reset_fits _ _),congrArg _⟩

theorem dot : dotProduct K.v K.u = -1 := by
  simp [v,u,digits,numeral,dotProduct,Fin.sum_univ_succ]
  ring

def initial (e : ℕ) := numeral K.b ([2,1,2] ++ K.y e K.r)

theorem cinit : Computable K.initial :=
  cnumeral _ (Eff.append (Computable.const _) K.comp)

def varying (t : ℝ) := put (K.M 0) K.slot t

theorem set_initial (e : ℕ) : K.M e = K.varying (K.initial e) := by
  ext i j l
  by_cases h : i = K.r
  · subst i
    fin_cases j <;> fin_cases l <;> simp [M,tileMatrices,varying,put,slot,initial]
  fin_cases j <;> fin_cases l <;> simp [M,tileMatrices,varying,put,slot,h,K.const _ h]

theorem distinct (t : ℝ) : Function.Injective (K.varying t) := by
  intro i j h
  have eq (a b : Fin 3) := congrArg (fun z : Mat 3 => z a b) h
  have a := eq 1 1
  simp [varying,slot,M,put,tileMatrices] at a
  have p : 0 < (K.b:ℝ) := by have := K.base; positivity
  by_cases hi : i = K.r
  · by_cases hj : j = K.r
    · exact hi.trans hj.symm
    simp [hi,hj] at a
    exact ((pow_pos p _).ne a).elim
  by_cases hj : j = K.r
  · simp [hi,hj,p.ne'] at a
  have u := eq 0 0
  have v := eq 0 2
  have z := eq 1 2
  simp [varying,slot,M,put,tileMatrices,hi,hj] at u v z
  simp [hi,hj] at a
  apply K.inj 0
  apply Prod.ext
  · apply recover_pair K.large (K.xfits i) (K.xfits j) u
    exact_mod_cast v
  apply recover_pair K.large (K.yfits 0 i) (K.yfits 0 j) a
  exact_mod_cast z

theorem injM (e : ℕ) : Function.Injective (K.M e) := by
  rw [set_initial]
  exact K.distinct _

end Kit

end Hist
end FeedbackProof
end
