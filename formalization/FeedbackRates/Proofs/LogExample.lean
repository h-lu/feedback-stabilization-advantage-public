module

public import FeedbackRates.Proofs.LogTrial
public import FeedbackRates.Proofs.MakeQuery

/-!
# The single-scalar unimodular example for reducing comparisons back to blocks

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

variable {x y a b : ℝ}

def examplePair (x y : ℝ) := duo !![-x,0;0,1/x] !![1/y,y;0,y]

theorem upper_ex (x y : ℝ) : upper (examplePair x y) := by
  intro i j r h
  rw [show j = 1 by omega,show r = 0 by omega]
  fin_cases i <;> rfl

theorem common (x y : ℝ) : commonLine (examplePair x y) := by
  refine ⟨![1,0],fun e => one_ne_zero (congrFun e 0),fun i => ⟨examplePair x y i 0 0,?_⟩⟩
  ext j
  fin_cases i <;> fin_cases j <;> simp [examplePair,duo,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem example_ok (h : 1 < x) (g : 1 < y) :
    regular (examplePair x y) ∧ unimod (examplePair x y) ∧ crossTest (examplePair x y) := by
  have px := zero_lt_one.trans h
  have py := zero_lt_one.trans g
  have d : (examplePair x y 0).det = -1 := by
    simp [examplePair,duo,Matrix.det_fin_two,px.ne']
  have f : (examplePair x y 1).det = 1 := by
    simp [examplePair,duo,Matrix.det_fin_two,py.ne']
  have a : unimod (examplePair x y) := by
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [d,f]
  refine ⟨fun i => abs_pos.mp ((a i).symm ▸ zero_lt_one),a,?_,?_,0,by rw [d];norm_num⟩
  · simp [crossing,examplePair,duo,abs_of_pos px,abs_of_pos py,max_lt_iff]
    exact ⟨⟨(inv_lt_one_of_one_lt₀ g).trans h,(inv_lt_one_of_one_lt₀ h).trans h⟩,
      (inv_lt_one_of_one_lt₀ h).trans g,(inv_lt_one_of_one_lt₀ g).trans g⟩
  intro c
  have e := congrArg (fun P : Mat 2 => P 0 1) c.eq
  simp [examplePair,duo,Matrix.mul_apply,Fin.sum_univ_two] at e
  nlinarith [mul_pos px py,mul_pos py (inv_pos.mpr px)]

theorem arithmetic (h : 1 < x) (g : 1 < y) (p : 0 < a) (q : 0 < b) :
    0 < lhs |(-x)/(1/x)| |y/(1/y)| (|1/x|/a) (|y|/(1/b)) ↔
      log a / log x < log b / log y := by
  have px := zero_lt_one.trans h
  have py := zero_lt_one.trans g
  have f : |(-x)/(1/x)| = x^2 := by simp [abs_of_pos px,sq]
  have j : |y/(1/y)| = y^2 := by simp [abs_of_pos py,sq]
  rw [lhs,f,j,abs_of_pos py,abs_of_pos (one_div_pos.mpr px),
    Real.log_pow,Real.log_pow,Real.log_div (one_div_pos.mpr px).ne' p.ne',
    Real.log_div py.ne' (one_div_pos.mpr q).ne',one_div,one_div,Real.log_inv,Real.log_inv,
    div_lt_div_iff₀ (Real.log_pos h) (Real.log_pos g)]
  push_cast
  constructor <;> intro k <;> linarith



theorem reverse_iff (h : 1 < x) (g : 1 < y) (p : 0 < a) (q : 0 < b)
    (r : Fin 2 → Vec 1) (e : ∀ j, r 0 j = a) (f : ∀ j, r 1 j = 1/b) :
    log a / log x < log b / log y ↔ F (extend (examplePair x y) r) < L (extend (examplePair x y) r) := by
  obtain ⟨z,_,c⟩ := example_ok h g
  have pr (i j) : 0 < r i j := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [e]; exact p
    rw [f]; exact one_div_pos.mpr q
  rw [(prove_lineTest _ z (upper_ex x y)).2 _ _ (by decide) pr,← arithmetic h g p q]
  have t : scalarTest (examplePair x y) r ↔
      0 < lhs |(-x)/(1/x)| |y/(1/y)| (|1/x|/a) (|y|/(1/b)) := by
    simp only [scalarTest,e,f,examplePair,duo,lhs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.of_apply]
    simp
  rw [← t]
  refine ⟨fun a => ⟨σ₀,c,a⟩,?_⟩
  rintro ⟨σ,d,w⟩
  have u := unique d (τ := σ₀) c
  subst σ
  exact w

def planeCode (q : Query) (i j l : ℕ) : ℚ :=
  if i = 0 then
    if j = 0 then (if l = 0 then -rat q.1 else 0)
    else (if l = 0 then 0 else 1 / rat q.1)
  else if l = 0 then (if j = 0 then 1 / rat q.2.1 else 0)
  else rat q.2.1

def encode (q : Query) : BlockInput :=
  (record 2 2 (planeCode q),[(q.2.2.1,pack (1 / rat q.2.2.2))])

theorem computable_encode : Computable encode := by
  unfold encode
  apply Computable.pair
  · apply crecord (const 2) (const 2)
    unfold planeCode
    fun_prop
  fun_prop

theorem read_encode (q : Query) :
    plane (encode q).1 = examplePair (rat q.1) (rat q.2.1) := by
  ext i j l
  unfold encode
  rw [show ∀ f, plane (record 2 2 f) i j l = (f i j l:ℝ) from fun f =>
    congrArg (Rat.cast : ℚ → ℝ) (cell_record f i j l)]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [planeCode,examplePair,duo]

theorem reduction (q : Query) (t : queryData q) :
    lineData (encode q) ∧ (encode q).2.length = 1 ∧ unimod (plane (encode q).1) ∧
      (lessLog q ↔ blockStrict (encode q)) := by
  have a : 1 < (rat q.1:ℝ) := by exact_mod_cast t.1
  have b : 1 < (rat q.2.1:ℝ) := by exact_mod_cast t.2.1
  have p : 0 < (rat q.2.2.1:ℝ) := by exact_mod_cast zero_lt_one.trans t.2.2.1
  have r : 0 < (rat q.2.2.2:ℝ) := by exact_mod_cast zero_lt_one.trans t.2.2.2
  have e (j : Fin 1) : extras (encode q) 0 j = (rat q.2.2.1:ℝ) := by
    fin_cases j; simp [extras,encode]
  have f (j : Fin 1) : extras (encode q) 1 j = 1 / (rat q.2.2.2:ℝ) := by
    fin_cases j; simp [extras,encode,pack_spec]
  obtain ⟨g,h,_⟩ := example_ok a b
  rw [lineData,blockData,invPair,blockStrict,read_encode]
  refine ⟨⟨⟨⟨⟨rfl,rfl,by simp [encode,record]⟩,g⟩,by simp [encode],?_⟩,common _ _⟩,
    rfl,h,reverse_iff a b p r (extras (encode q)) e f⟩
  intro i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact p.trans_eq (e j).symm
  exact (one_div_pos.mpr r).trans_eq (f j).symm

end LogTest
end FeedbackProof
end
