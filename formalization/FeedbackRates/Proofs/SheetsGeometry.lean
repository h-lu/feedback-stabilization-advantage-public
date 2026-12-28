module

public import FeedbackRates.Proofs.SheetsMultiplicities

/-!
# The side length and transverse weight for a prescribed range of orders

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

open LogMatrix.Patch.Contact
open Contact.Divided
open Contact.Divided.Refined (ratio ratio_pos digits_positive digits_one)

def unitSide (C n : ℕ) := ratio C * n

def side (N C n : ℕ) := N*unitSide C n

def penalty (N C : ℕ) := 8192*N*C*Refined.digits C

def transverse (N C : ℕ) := N*C*ratio C

theorem base_le (C : ℕ) : C ≤ ratio C := by
  have z := digits_positive C
  refine (Nat.le_self_pow (show 4 ≠ 0 by decide) C).trans ?_
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) z)

theorem dimensions (v : 0 < N) (s : N ≤ C) (u : 0 < n) :
    0 < unitSide C n ∧ N*n ≤ unitSide C n ∧ n ≤ side N C n ∧
      0 < side N C n ∧ 0 < transverse N C ∧ 0 < penalty N C := by
  have h := v.trans_le s
  have p := ratio_pos h
  have j := digits_positive C
  unfold side unitSide transverse penalty
  exact ⟨by positivity,Nat.mul_le_mul_right n (s.trans (base_le C)),
    (Nat.le_mul_of_pos_left n p).trans (Nat.le_mul_of_pos_left _ v),
    by positivity,by positivity,by positivity⟩

theorem counted (h : T = side N C n) :
    4*(24*(32*n*((32*C*T)*(32*C*T*(32*C*T))))*penalty N C) = 3*T^4 := by
  rw [h]
  unfold penalty side unitSide ratio
  ring

theorem gap_bound (v : 0 < N) (s : N ≤ C) :
    2*log ((transverse N C:ℝ)+1) + 8 ≤ 124*Refined.digits C := by
  have h := v.trans_le s
  have h' : (1:ℝ) ≤ C := by exact_mod_cast h
  have n' : (N:ℝ) ≤ C := by exact_mod_cast s
  have l : (transverse N C:ℝ)+1 ≤ (C:ℝ)^2*((ratio C:ℝ)+1) := by
    unfold transverse
    push_cast
    linarith only [one_le_pow₀ h' (n:=2),mul_le_mul_of_nonneg_right n'
      (show 0 ≤ (C:ℝ)*ratio C by positivity)]
  have k := Real.log_le_log (by positivity) l
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at k
  linarith only [k,Refined.ratio_bound h,Refined.log_digits C]

theorem pay_rows (v : 0 < N) (f : N ≤ C) (s : 0 < n) (h : T = side N C n) :
    5*(T:ℝ)+(((32*C*T:ℕ):ℝ)+(↑(32*n:ℕ):ℝ))*(2*log ((transverse N C:ℝ)+1)+8)
      ≤ (penalty N C:ℝ)*(4*unitSide C n) := by
  have a : (1:ℝ) ≤ C := by exact_mod_cast v.trans_le f
  have b : (n:ℝ) ≤ T := Nat.cast_le.mpr (h.symm ▸ (dimensions v f s).2.2.1)
  have y : 32*(C:ℝ)*T+32*n ≤ 64*C*T := by
    linarith [le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) T) a]
  have k := mul_le_mul_of_nonneg_right y (show 0 ≤ 124*(Refined.digits C:ℝ) by positivity)
  have u := mul_le_mul_of_nonneg_left (gap_bound v f)
    (show 0 ≤ 32*(C:ℝ)*T+32*n by positivity)
  have m := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) T)
    (one_le_mul_of_one_le_of_one_le a (digits_one C))
  rw [h] at k u m ⊢
  unfold side penalty at *
  push_cast at *
  linarith only [k,u,m,show 0 ≤ (N:ℝ)*unitSide C n by positivity]

end Sheets
end Kummer
end FeedbackProof
end
