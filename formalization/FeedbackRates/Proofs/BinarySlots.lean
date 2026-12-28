module

public import FeedbackRates.Proofs.BinaryReduction
public import FeedbackRates.Proofs.SlotCompleteness

/-!
# Two variable entries in one row of a fixed two-letter family

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Eff Binary

theorem prove_twoModes :
  ∃ (d : ℕ) (A : Family 2 d) (u v : Slot 2 d) (a b : Fin d),
    rational A ∧ positiveTri A ∧ L A = 1 ∧ allowedSlots u v ∧ u.2.1 = v.2.1 ∧
    (∀ x y : ℚ, let B := fill A u v x y
                Function.Injective B ∧ positiveTri B ∧ L B = 1 ∧ critical B a b ∧ optimum B (1/2)) ∧
    slotComplete A u v true ∧ slotComplete A u v false := by
  obtain ⟨d,P,i,j,k,ij,jk,ik,h⟩ := halt_counter
  let l : Vec d := (1/2:ℝ) • axis i
  let A := B P l
  let C := fill A (slot j) (slot k)
  have a : rational A := Binary.rat P l (fun t => by simp [l])
  have b (x y : ℝ) : C x y = B P (l + (x/4) • axis j + (y/4) • axis k) := by
    simpa only [mul_div_cancel₀ _ (show (4:ℝ) ≠ 0 by norm_num)] using fill_eq P l j k
      (by simp [l,axis,ij.symm]) (by simp [l,axis,ik.symm]) jk (x/4) (y/4)
  have r (x y : ℝ) : L (C x y) = ↑(1:ℚ) := by rw [b,(critical_rate _ _).2.2,Rat.cast_one]
  have inj (x y) : Function.Injective (C x y) := by rw [b]; exact injective _ _
  let x (n : ℕ) := -8 * (n:ℝ)
  let y (n : ℕ) := 4 * (n:ℝ)^2
  have e (n) : C (x n) (y n) = B P (Binary.row i j k n) := by
    rw [b,Binary.row,smul_smul]
    simp only [l,x,y,show -8 * (n:ℝ) / 4 = n * (-2) by ring,
      show 4 * (n:ℝ)^2 / 4 = (n:ℝ)^2 by ring]
  have z (n) : halt n ↔ F (C (x n) (y n)) < L (C (x n) (y n)) := by rw [e,h]
  have en := Exact.nat (Computable.id (α := ℕ))
  have px : Exact x := (Exact.constant ⟨-8,by norm_num⟩).mul en
  have py : Exact y := by
    simpa only [y,pow_two,id_eq] using
      (Exact.constant (x := (4:ℝ)) ⟨4,by simp⟩).mul (en.mul en)
  have q := slot_all (by decide) (by omega) a (fun n => inj (x n) (y n))
    1 r px py (fun n => Zval.mul ⟨-8,by norm_num⟩ (Zval.nat n))
    (fun n => Zval.four.mul ((Zval.nat n).pow 2)) z
  refine ⟨d+2,A,slot j,slot k,0,last d,a,positive P l,(critical_rate P l).2.2,
    distinct j k jk,rfl,fun u v => ?_,q true,q false⟩
  change Function.Injective (C u v) ∧ positiveTri (C u v) ∧ L (C u v) = 1 ∧
    critical (C u v) 0 (last d) ∧ optimum (C u v) (1/2)
  rw [b]
  exact ⟨injective _ _,positive _ _,(critical_rate _ _).2.2,
    (critical_rate _ _).1,(critical_rate _ _).2.1⟩

end FeedbackProof
end
