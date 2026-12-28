module

public import FeedbackRates.Proofs.LineTest
public import FeedbackRates.Proofs.DirectBlocks
public import FeedbackRates.Proofs.FixedRecords

/-!
# A rational triangularizing basis from a nonzero commutator row

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

def J (A : Family 2 2) := A 0 * A 1 - A 1 * A 0
def row (A : Family 2 2) := if J A 0 0 = 0 ∧ J A 0 1 = 0 then J A 1 else J A 0
def front (x y : ℝ) : Mat 2 := if x = 0 then 1 else !![0,1;1,y/x]
def back (x y : ℝ) : Mat 2 := if x = 0 then 1 else !![-(y/x),1;1,0]
def U (A : Family 2 2) := front (row A 0) (row A 1)
def V (A : Family 2 2) := back (row A 0) (row A 1)
def tri (A : Family 2 2) := fun i => U A * A i * V A

@[simp] theorem uv (A : Family 2 2) : U A * V A = 1 := by
  unfold U V front back
  split
  · simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

@[simp] theorem vu (A : Family 2 2) : V A * U A = 1 := by
  unfold U V front back
  split
  · simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem intertwine (A : Family 2 2) (i) : U A * A i = tri A i * U A := by
  rw [tri,Matrix.mul_assoc _ (V A),vu,Matrix.mul_one]

theorem inverse_det {P Q : Mat d} (e : Q*P = 1) : P.det ≠ 0 := by
  intro h
  have f := congrArg Matrix.det e
  simp [Matrix.det_mul,h] at f

theorem reg (h : regular A) : regular (tri A) := by
  intro i
  have p := inverse_det (vu A)
  have f := congrArg Matrix.det (intertwine A i)
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ (U A).det] at f
  rw [← mul_left_cancel₀ p f]
  exact h i

theorem commutes (h : Commute (A 0) (A 1)) : tri A = A := by
  have e : J A = 0 := sub_eq_zero.mpr h.eq
  funext i
  simp [tri,U,V,front,back,row,e]

theorem nonzero (h : ¬ Commute (A 0) (A 1)) : ¬ (row A 0 = 0 ∧ row A 1 = 0) := by
  have e : J A ≠ 0 := fun t => h (sub_eq_zero.mp t)
  intro s
  unfold row at s
  split at s
  · rename_i f
    apply e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f.1,f.2,s.1,s.2]
  contradiction

theorem kernel {x : Vec 2} (h : ∀ i, ∃ c : ℝ, (A i).mulVec x = c • x) :
    dotProduct (row A) x = 0 := by
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  have z : (J A).mulVec x = 0 := by
    rw [J,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ha,hb,
      Matrix.mulVec_smul,Matrix.mulVec_smul,ha,hb,smul_comm,sub_self]
  unfold row
  split
  · exact congrFun z 1
  exact congrFun z 0

theorem axis_image {x : Vec 2} (p : ¬ Commute (A 0) (A 1))
    (h : ∀ i, ∃ c : ℝ, (A i).mulVec x = c • x) : (U A).mulVec x 1 = 0 := by
  have a := kernel h
  rw [dotProduct,Fin.sum_univ_two] at a
  by_cases n : row A 0 = 0
  · have e : row A 1 ≠ 0 := fun t => nonzero p ⟨n,t⟩
    simpa [U,front,n,e] using (show x 1 = 0 by simpa [n,e] using a)
  simp [U,front,n,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  field_simp
  linarith

theorem upper_tri (p : ¬ Commute (A 0) (A 1)) (h : commonLine A) : upper (tri A) := by
  obtain ⟨x,v,t⟩ := h
  let z := (U A).mulVec x
  have e : z 1 = 0 := axis_image p t
  have g : z 0 ≠ 0 := by
    intro f
    have b : z = 0 := by ext i; fin_cases i <;> simp [e,f]
    apply v
    have w := congrArg (V A).mulVec b
    unfold z at w
    simpa [Matrix.mulVec_mulVec] using w
  intro i j k a
  obtain ⟨c,b⟩ := t i
  have y : (tri A i).mulVec z = c • z := by
    unfold z
    rw [Matrix.mulVec_mulVec,← intertwine,← Matrix.mulVec_mulVec,b,Matrix.mulVec_smul]
  have m := congrFun y 1
  have u : tri A i 1 0 = 0 := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,e,g] using m
  rwa [show j = 1 by omega,show k = 0 by omega]

end LogTest
end FeedbackProof
end
