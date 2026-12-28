module

public import FeedbackRates.Proofs.FiniteDifferences
public import FeedbackRates.Proofs.DirectBlocks

/-!
# Unitriangular integer counters for polynomial observations

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Subseq
open List
variable {u v w ξ : Word 2} {a b i j n : ℕ}

structure Counter (d : ℕ) where
  A : Family 2 d
  v : Vec d
  int : integral A
  tri : upper A
  diag : ∀ i j, A i j j = 1
  init : lattice v

namespace Counter

def state (P : Counter d) (w : Word 2) := (FeedbackProof.prod P.A w).mulVec P.v

theorem step (P : Counter d) (w : Word 2) (i : Fin 2) :
    P.state (w ++ [i]) = (P.A i).mulVec (P.state w) := by
  rw [state,prod_act,state,prod_cons,prod_nil,Matrix.one_mul]

def cat (P : Counter d) (Q : Counter k) : Counter (d+k) where
  A := Direct.pair P.A Q.A
  v := Fin.append P.v Q.v
  int := by
    intro i a b
    change Zval _
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp [Direct.pair,Direct.diag] <;> first | exact P.int i _ _ | exact Q.int i _ _
  tri := by
    intro i a b h
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp [Direct.pair,Direct.diag]
    · apply P.tri; exact h
    apply Q.tri; exact (Fin.natAdd_lt_natAdd_iff _).mp h
  diag := by
    intro i a
    induction a using Fin.addCases <;> simp [Direct.pair,P.diag,Q.diag]
  init := by
    intro a
    induction a using Fin.addCases <;> simp <;> first | exact P.init _ | exact Q.init _

@[simp] theorem cat_left (P : Counter d) (Q : Counter k) (w : Word 2) (i : Fin d) :
    (P.cat Q).state w (i.castAdd k) = P.state w i := by
  simp [cat,state,Direct.pair_act]

@[simp] theorem cat_right (P : Counter d) (Q : Counter k) (w : Word 2) (i : Fin k) :
    (P.cat Q).state w (i.natAdd d) = Q.state w i := by
  simp [cat,state,Direct.pair_act]

def extend (P : Counter d) (x : ℝ) (px : Zval x) (j : Fin 2 → Fin d) : Counter (d+1) where
  A := fun i => Matrix.of (Fin.cons (α := fun _ => Vec (d+1))
      (Fin.cons (α := fun _ => ℝ) 1 (fun l => if j i = l then 1 else 0))
      (fun l => Fin.cons (α := fun _ => ℝ) 0 (P.A i l)))
  v := Fin.cons (α := fun _ => ℝ) x P.v
  int := by
    intro i a b
    change Zval _
    induction a using Fin.cases <;> induction b using Fin.cases <;> simp
    exact P.int _ _ _
  tri := by
    intro i a b h
    induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp_all; exact P.tri _ _ _ (by omega)
  diag := by intro i a;induction a using Fin.cases <;> simp [P.diag]
  init := by
    intro a
    induction a using Fin.cases <;> simp <;> first | exact px | exact P.init _

theorem extended (P : Counter d) (x : ℝ) (px : Zval x) (j : Fin 2 → Fin d) (w : Word 2)
    (l : Fin d) : (P.extend x px j).state w l.succ = P.state w l := by
  induction w using List.reverseRecOn generalizing l with
  | nil => simp [state,extend]
  | append_singleton w i ih =>
    rw [step,step]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,ih]
    simp [extend]

theorem extended_top (P : Counter d) (x : ℝ) (px : Zval x) (j : Fin 2 → Fin d)
    (w : Word 2) (i : Fin 2) :
    (P.extend x px j).state (w ++ [i]) 0 =
      (P.extend x px j).state w 0 + P.state w (j i) := by
  rw [step]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,extended]
  simp [extend,ite_mul]

def nil : Counter 1 where
  A := fun _ => 1
  v := 0
  int := by intro i a b;change Zval _;simp [Matrix.one_apply]
  tri := by intro i a b h;omega
  diag := by simp
  init := by intro; exact Zval.zero

end Counter

theorem realize {f : Fun} (h : Counted f) :
    ∃ d, ∃ P : Counter d, ∃ i, ∀ w, P.state w i = f w := by
  obtain ⟨z,n,b⟩ := h
  induction n generalizing f with
  | zero =>
    rw [degree] at b
    exact ⟨1,Counter.nil,0,fun w => by simp [Counter.nil,Counter.state,b]⟩
  | succ n ih =>
    rw [degree] at b
    have d (i : Fin 2) (w : Word 2) : Zval (diff f i w) := by
      rw [diff,sub_eq_add_neg]
      exact Zval.add (z _) (Zval.neg (z _))
    obtain ⟨r,P,j,p⟩ := ih (d 0) (b 0)
    obtain ⟨s,Q,l,q⟩ := ih (d 1) (b 1)
    let R := P.cat Q
    let I : Fin 2 → Fin (r+s) := ![j.castAdd s,l.natAdd r]
    have e (w : Word 2) (i : Fin 2) : R.state w (I i) = diff f i w := by
      fin_cases i <;> simp [I,R,p,q]
    refine ⟨r+s+1,R.extend (f []) (z []) I,0,?_⟩
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [Counter.state,Counter.extend]
    | append_singleton w i ih =>
      rw [Counter.extended_top,ih,e,diff]; ring

end Subseq
end FeedbackProof
end
