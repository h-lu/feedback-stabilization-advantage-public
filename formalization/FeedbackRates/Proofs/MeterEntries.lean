module

public import FeedbackRates.Proofs.IntegralBlocks
public import FeedbackRates.Proofs.MeterBounded

/-!
# Integer entries and separation of lifted modes from the three returns

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Meter
variable {G : Family m 4} {f g : Vec 4}

theorem lift_int (h : lattice f) (i j) : Zval (liftPlane f i j) := by
  simp only [liftPlane,Matrix.of_apply]
  split_ifs <;> first | exact h _ | exact Zval.one | exact Zval.zero

theorem return_int (i : Fin 3) (j l : Fin 2) : Zval (returns i j l) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [returns]

theorem integer_meter (a : integral G) (b : lattice f) (c : lattice g) :
    integral (meter G f g) := by
  apply integral_append (integral_extend a (fun _ _ => Zval.one))
  intro i
  exact Zval.matrix (Zval.matrix (lift_int b) (return_int i))
    (fun i j => lift_int c j i)

def column (P : Mat 5) := (P 0 4,P 4 4)

theorem column_H (G : Family m 4) (i : Fin m) : column (H G i) = (0,1) := by
  change (H G i (Fin.castAdd 1 (0 : Fin 4)) (Fin.natAdd 4 (0 : Fin 1)),
    H G i (Fin.natAdd 4 (0 : Fin 1)) (Fin.natAdd 4 (0 : Fin 1))) = _
  rfl

theorem column_J (p : f 0 = 1) (g : Vec 4) (j : Fin 3) :
    column (liftPlane f * returns j * (liftPlane g).transpose) =
      (returns j 0 1,returns j 1 1) := by
  simp [column,Matrix.mul_apply,Fin.sum_univ_two,liftPlane,p]

theorem injective_meter (a : Function.Injective G) (p : f 0 = 1) (g : Vec 4) :
    Function.Injective (meter G f g) := by
  apply append_inj (Block.injective_extend a _)
  · intro i j h
    have z := congrArg column h
    rw [column_J p,column_J p] at z
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [returns] at z
  intro i j h
  have z := congrArg column h
  rw [column_J p] at z
  change column (H G i) = _ at z
  rw [column_H] at z
  fin_cases j <;> norm_num [returns] at z

end Meter
end FeedbackProof
end
