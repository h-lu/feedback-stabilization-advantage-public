module

public import FeedbackRates.Proofs.AxisLimits

/-!
# Rational coefficients and independent slots in the upper row

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

def Qval (x : ℝ) := ∃ q : ℚ, x = q

namespace Qval
variable {x y : ℝ}

@[simp] theorem cast (q : ℚ) : Qval q := ⟨q,rfl⟩
@[simp] theorem zero : Qval 0 := ⟨0,by simp⟩
@[simp] theorem one : Qval 1 := ⟨1,by simp⟩
@[simp] theorem two : Qval 2 := ⟨2,by simp⟩
@[simp] theorem four : Qval 4 := ⟨4,by simp⟩
@[simp] theorem sixteen : Qval 16 := ⟨16,by norm_num⟩
theorem of_int (h : Zval x) : Qval x := by obtain ⟨z,rfl⟩ := h; exact ⟨z,by simp⟩
@[simp] theorem inv (h : Qval x) : Qval x⁻¹ := by obtain ⟨q,rfl⟩ := h; exact ⟨q⁻¹,by simp⟩
@[simp] theorem neg (h : Qval x) : Qval (-x) := by obtain ⟨q,rfl⟩ := h; exact ⟨-q,by simp⟩
@[simp] theorem add (h : Qval x) (g : Qval y) : Qval (x+y) := by
  obtain ⟨q,rfl⟩ := h; obtain ⟨r,rfl⟩ := g; exact ⟨q+r,by simp⟩
@[simp] theorem mul (h : Qval x) (g : Qval y) : Qval (x*y) := by
  obtain ⟨q,rfl⟩ := h; obtain ⟨r,rfl⟩ := g; exact ⟨q*r,by simp⟩
@[simp] theorem div (h : Qval x) (g : Qval y) : Qval (x/y) := by
  obtain ⟨q,rfl⟩ := h; obtain ⟨r,rfl⟩ := g; exact ⟨q/r,by simp⟩
@[simp] theorem ite (p : Prop) [Decidable p] (a : Qval x) (b : Qval y) :
    Qval (if p then x else y) := by split <;> assumption
@[simp] theorem unit (i j : Fin d) : Qval (axis i j) := by simp [axis,Pi.single_apply]

end Qval

namespace Binary
open Subseq Pivot
variable (P : Counter d) (l : Vec d) (i j : Fin d)

theorem rat (h : ∀ i, Qval (l i)) : rational (B P l) := by
  have a (i j k) : Qval (P.A i j k) := Qval.of_int (P.int i j k)
  have v (j) : Qval (P.v j) := Qval.of_int (P.init j)
  intro i j k
  change Qval _
  induction j using layers_ind <;> induction k using layers_ind <;>
    fin_cases i <;> simp [B,bitPair,duo,a,v,h]

def slot : Slot 2 (d+2) := (1,0,mid i)

theorem distinct (e : i ≠ j) : allowedSlots (slot i) (slot j) :=
  ⟨rfl,by simp [slot,e],lt_top _,lt_top _⟩

theorem put_eq (a : l i = 0) (x : ℝ) :
    put (B P l) (slot i) (4*x) = B P (l + x • axis i) := by
  ext b t u
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · simp [put,slot,B,bitPair,duo]
  induction t using layers_ind <;> induction u using layers_ind <;>
    simp [put,slot,B,bitPair,duo,Prod.ext_iff,Ne.symm (m_ne i),Ne.symm (m_last i)]
  rename_i j
  by_cases eq : j = i
  · simp [eq,a]
  simp [eq,axis]

theorem fill_eq (a : l i = 0) (b : l j = 0) (e : i ≠ j) (x y : ℝ) :
    fill (B P l) (slot i) (slot j) (4*x) (4*y) = B P (l + x • axis i + y • axis j) := by
  rw [fill,put_eq _ _ _ a,put_eq]
  simp [b,axis,e.symm]

theorem unit_template (a : ∀ i, Qval (l i)) (b : l i = 0) :
    bitTemplate (fun t : ℝ => put (B P l) (slot i) (4*t)) := by
  refine ⟨P.A,P.v,l,axis i,1,P.int,P.tri,P.diag,P.init,a,Qval.unit _,?_,by simp,?_⟩
  · intro j k
    change Qval _
    simp [Matrix.one_apply]
  intro t j
  dsimp only
  rw [put_eq _ _ _ b,Matrix.one_mul,Matrix.mul_one]

end Binary
end FeedbackProof
end
