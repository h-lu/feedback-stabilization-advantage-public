module

public import FeedbackRates.Proofs.CycleMiddle
public import FeedbackRates.Proofs.Words

/-!
# Exact propagation along groups of zeros followed by one

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

def amp (r c d' : ℝ) : ℝ := if r = 1 then c else d'

def point (r s c d' x y : ℝ) : Vec 3 := ![x,amp r c d' * liftO r s y,1]

def groups (Z : ℕ → ℕ) : ℕ → Word 2
  | 0 => []
  | i+1 => groups Z i ++ List.replicate (count Z i 1) 0 ++ [1]

theorem groups_count (z : Cycle p q Z) (j : ℕ) :
    (groups Z j).count 0 = Z j ∧ (groups Z j).count 1 = j := by
  induction j with
  | zero => simp [groups,z.zero]
  | succ j e =>
    simp only [groups,List.count_append,List.count_replicate,e.1,e.2]
    simp [← z.jump]

theorem zeros (n : ℕ) (b u v x y : ℝ) (t : if r = 1 then d' = 0 else c = 0) :
    (prod (chart a b r s c d' u v) (List.replicate n (0:Fin 2))).mulVec ![x,amp r c d'*y,1] =
      ![a^n*x,amp r c d'*liftZ r n y,1] := by
  induction n with
  | zero => simp [lift_zero]
  | succ n ih =>
    rw [List.replicate_succ',prod_act,ih,lift_add r n 1]
    by_cases g : r = 1
    · subst r
      ext i
      fin_cases i <;> simp [chart,duo,amp,liftZ,Matrix.mulVec,dotProduct,Fin.sum_univ_three,pow_succ]
        <;> ring
    have m : c = 0 := by simpa [g] using t
    ext i
    fin_cases i <;> simp [chart,duo,amp,liftZ,Matrix.mulVec,dotProduct,Fin.sum_univ_three,pow_succ,g,m]
      <;> ring

theorem one_step (a b u v x y : ℝ) (t : if r = 1 then d' = 0 else c = 0) :
    (chart a b r s c d' u v 1).mulVec ![x,amp r c d'*y,1] =
      point r s c d' (b*x+(v+u*amp r c d'*y)) y := by
  by_cases g : r = 1
  · have m : d' = 0 := by simpa [g] using t
    ext i
    fin_cases i <;> simp [chart,duo,amp,liftO,point,Matrix.mulVec,dotProduct,Fin.sum_univ_three,g,m]
      <;> ring
  ext i
  fin_cases i <;> simp [chart,duo,amp,liftO,point,Matrix.mulVec,dotProduct,Fin.sum_univ_three,g]
    <;> ring

def trans (a b u v : ℝ) (Z : ℕ → ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, W a b Z (j+1) * (v+u*f (j+1))

theorem play (h : seriesData a b r s) (t : if r = 1 then d' = 0 else c = 0)
    (l : Cycle p q Z) (m : Track r s q Z f) (i : ℕ) (x : ℝ) :
    (prod (chart a b r s c d' u v) (groups Z i)).mulVec (point r s c d' x (f 0)) =
      point r s c d' (a^(Z i)*b^i*(x+trans a b (u*amp r c d') v Z f i)) (f i) := by
  induction i with
  | zero => simp [groups,l.zero,trans]
  | succ i ih =>
    rw [groups,prod_act,prod_act,ih]
    unfold point
    rw [zeros _ _ _ _ _ _ t,← m.step,prod_cons,prod_nil,Matrix.one_mul,one_step _ _ _ _ _ _ t]
    congr 1
    rw [trans,trans,Finset.sum_range_succ,← add_assoc x,mul_add (a^Z (i+1)*b^(i+1)),W,← mul_assoc
      (a^Z (i+1)*b^(i+1)),mul_inv_cancel₀ (mul_pos (pow_pos h.pa _) (pow_pos h.pb _)).ne',one_mul]
    rw [l.jump i 1,pow_add,pow_succ]
    ring

end Mech
end FeedbackProof
end
