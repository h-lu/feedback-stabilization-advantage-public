module

public import FeedbackRates.Proofs.ClausCompletion
public import FeedbackRates.Proofs.LayerEntries
public import FeedbackRates.Proofs.SlotCompleteness

/-!
# Two free entries in the last column and the fixed denominator factor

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

def base (x y : ℝ) : Vec 6 := ![1,0,1,x,y,1]
def A := assemble K (base 0 0)
def left (k : ℕ) : Slot (k+2) 6 := (beta k,3,5)
def right (k : ℕ) : Slot (k+2) 6 := (beta k,4,5)
def coef := R K * (1-(R K^2)⁻¹)
def one (e : ℕ) := coef K * (number K e:ℝ)^2
def two (e : ℕ) := coef K * number K e

theorem allowed (k) : allowedSlots (left k) (right k) :=
  ⟨rfl,by simp [left,right],by change (3:Fin 6) < 5;decide,by change (4:Fin 6) < 5;decide⟩

@[simp] theorem at5 (x y : ℝ) : base x y 5 = 1 := by simp [base]

theorem coef_pos : 0 < coef K :=
  mul_pos (pos K) (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (big K) (by decide))))

theorem entry : A K (beta k) 0 5 = coef K := by
  simp [A,Y,down,Matrix.vecMulVec,base,coef]

theorem update (x y : ℝ) :
    fill (A K) (left k) (right k) (coef K*x) (coef K*y) = assemble K (base x y) := by
  ext i j r
  induction i using cases3
  · rename_i i
    have n : i.castAdd 2 ≠ beta k := Ne.symm (sep_indices i (1 : Fin 2))
    simp [A,fill,put,left,right,n]
  · have n : alpha k ≠ beta k := by simp [alpha,beta]
    simp [A,fill,put,left,right,n]
  have l (z : Vec 6) : Y (R K) z j r = R K *
      ((R K^2)⁻¹ * (if j = r then 1 else 0) + (1-(R K^2)⁻¹) * (z j * finalVec r)) := by
    simp [Y,down,Matrix.vecMulVec,Matrix.one_apply]
  simp only [A,fill,put,left,right,Matrix.of_apply,as_Y,l,Prod.mk.injEq,true_and]
  by_cases r5 : r = 5
  · subst r
    fin_cases j <;> simp [base,coef,mul_assoc]
  simp [r5,finalVec,axis]

theorem update_free (x y : ℝ) :
    fill (A K) (left k) (right k) x y = assemble K (base (x/coef K) (y/coef K)) := by
  simpa only [mul_div_cancel₀ _ (coef_pos K).ne'] using update K (x/coef K) (y/coef K)

theorem update_code :
    fill (A K) (left k) (right k) (one K e) (two K e) = assemble K (initial K e) := by
  rw [one,two,update]
  simp [initial,base,vec]

theorem updates (x y : ℝ) : Function.Injective (fill (A K) (left k) (right k) x y) ∧
    positiveTri (fill (A K) (left k) (right k) x y) ∧ L (fill (A K) (left k) (right k) x y) = 1 := by
  rw [update_free]
  exact ⟨different _ (at5 _ _),good _ (at5 _ _),rate _ (at5 _ _)⟩

theorem direct_gain (s : K.represents (fun e _ => halt e)) :
    halt e ↔ F (fill (A K) (left k) (right k) (one K e) (two K e)) <
      L (fill (A K) (left k) (right k) (one K e) (two K e)) := by
  rw [update_code,gain_iff _ _ s]


@[simp] theorem nat_rat (n : ℕ) : Qval n := Qval.of_int (Zval.nat n)
@[simp] theorem sub_rat {a b : ℝ} (h : Qval a) (g : Qval b) : Qval (a-b) :=
  by rw [sub_eq_add_neg]; exact h.add g.neg
@[simp] theorem pow_rat {x : ℝ} (h : Qval x) (n : ℕ) : Qval (x^n) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q^n,by simp⟩

theorem rat_ob (j : Fin 6) : Qval (observe K j) := by
  fin_cases j <;> simp (config := {maxDischargeDepth := 12}) [observe,test,R]

theorem rat_tiles (i : Fin k) (j r : Fin 6) : Qval (ordinary K i j r) := by
  fin_cases j <;> fin_cases r <;> simp (config := {maxDischargeDepth := 12}) [ordinary,tiles,lift,p,q,u,v,R]

theorem rat_A : rational (A K) := by
  have a : Qval (R K) := nat_rat _
  have b (j) : Qval (base 0 0 j) := by fin_cases j <;> simp [base]
  intro i j r
  change Qval _
  induction i using cases3
  · rw [A,as_left]; exact rat_tiles _ _ _ _
  · simp (config := {maxDischargeDepth := 12}) [A,X,up,a,firstVec,Matrix.vecMulVec,Matrix.one_apply,rat_ob]
  simp (config := {maxDischargeDepth := 12}) [A,Y,down,a,finalVec,Matrix.vecMulVec,Matrix.one_apply,b]

theorem exact_coef : Qval (coef K) := by rw [← entry]; exact rat_A K _ _ _

theorem exact_one : Eff.Exact (one K) :=
  (Eff.Exact.constant (exact_coef K)).mul (Eff.Exact.nat (cnumber K)).sq

theorem exact_two : Eff.Exact (two K) :=
  (Eff.Exact.constant (exact_coef K)).mul (Eff.Exact.nat (cnumber K))

end Claus
end FeedbackProof
end
