module

public import FeedbackRates.Proofs.SheetsGeometry

/-!
# Simultaneous integral moment constraints for all root orders on any dense subset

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

theorem many (v : 0 < N) (a : N ≤ C) (z : 0 < n) (h : T = side N C n)
    (p : ∀ i, box T (w i)) (g : 3*T^4 < 4*Fintype.card ι) (f : Fintype.card ι ≤ T^4) :
    ∃ c : ι → ℤ, admissible w T (unitSide C n) C n c := by
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆⟩ := dimensions v a z
  have t : N ≤ unitSide C n := (Nat.le_mul_of_pos_right _ z).trans p₂
  have s : (1:ℝ) ≤ 4*unitSide C n := by exact_mod_cast Nat.mul_pos (by decide : 0 < 4) p₁
  obtain ⟨c,y,m,d⟩ := Refined.choose_arrays p s (count_bound v h t f)
    (show 1 ≤ penalty N C from p₆) (L:=32*C*T) (R:=32*n)
    (by have e := counted h; omega) (pay_rows v a z h)
  have e : transverse N C*n = C*T := by rw [h]; unfold side transverse unitSide; ring
  have k := exact_region p₅ p d le_rfl (show 32*C*T ≤ transverse N C*(32*n) by
    linarith only [e])
  refine ⟨c,y,fun i => ?_,Refined.equations.mpr ?_⟩
  · have m₁ := (two_bounds (4*unitSide C n)).1
    rw [Nat.cast_mul,Nat.cast_ofNat] at m₁
    have b := (m i).trans m₁
    rw [← Int.cast_abs,← Nat.cast_natAbs] at b
    exact_mod_cast b
  have u : n ≤ C*T :=
    (p₃.trans (Nat.le_mul_of_pos_left _ (v.trans_le a))) |>.trans_eq (by rw [h])
  have j : 0 < C*T := z.trans_le u
  apply Contact.restrict (rectangle (e:=4*n) (j:=12*C*T+4*n) k ?_) (Nat.le_succ _) le_rfl
  linarith only [e,u,j]

theorem supply (v : 0 < N) (a : N ≤ C) (z : 0 < n) (h : T = side N C n) :
    ∃ c : Grid T → ℤ, admissible (cells T) T (unitSide C n) C n c := by
  have p : 0 < T := h.symm ▸ (dimensions v a z).2.2.2.1
  refine many v a z h (Divided.covers _) ?_ (count T).le
  rw [count]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

end Sheets
end Kummer
end FeedbackProof
end
