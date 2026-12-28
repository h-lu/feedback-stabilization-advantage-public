module

public import FeedbackRates.Proofs.SheetsSizes

/-!
# Simultaneous vanishing of binomial moments at all positive radicals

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

open Estimate (included)
variable {r : Fin 4 → A} {g : G}
open LogMatrix.Patch.Contact
open Contact.Divided
variable {l : Cell}

def admissible (w : ι → Cell) (T U C n : ℕ) (c : ι → ℤ) : Prop :=
  c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ 4^(4*U)) ∧
    ∀ e < 4*n+1, cancellations w (12*C*T+4*n) (times w c e)

theorem weighted (s : admissible w T U C n c) (x : Divided.width l ≤ 4*n) :
    moments w (fun i => (coeff w c l i:ℝ)) (12*C*T) := by
  rw [coeff_real]
  have d : Contact.depth w (fun i => (c i:ℝ)) (12*C*T+Divided.width l) (1+Divided.width l) :=
    Contact.restrict (Refined.equations.mp s.2.2) (by omega) (by omega)
  have a := multi_depth d 0 Nat.zero_lt_one
  simpa only [weight,moments,pow_zero,mul_one] using a

theorem coeff_bound (s : admissible w T U C n c) (v : 0 < N) (h : T = N*U)
    (z : N*n ≤ U) (y : ∀ i, box T (w i)) (x : Divided.width l ≤ 4*n) (i : ι) :
    |(coeff w c l i:ℝ)| ≤ exp (16*U) := by
  have a : |(c i:ℝ)| ≤ exp (8*U) := by
    have z₀ := (two_bounds (4*U)).2
    push_cast at z₀
    rw [← mul_assoc] at z₀
    norm_num at z₀
    apply le_trans _ z₀
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Nat.cast_le (α:=ℝ) |>.mpr (s.2.1 i)
  rw [coeff,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,
    show 16*(U:ℝ) = 8*U+8*U by ring,Real.exp_add]
  exact mul_le_mul a (choose4_bound v h z (y i) x) (by positivity) (by positivity)

theorem propagate (v : 0 < b) (a : b ≤ N) (h : T = N*U) (j : 0 < n) (z : N*n ≤ U)
    (s : admissible w T U C n c) (y : ∀ i, box T (w i)) (f : Fintype.card ι ≤ T^4)
    (u : marked b t r) (e : Estimate.cost t B) (q : funded B N C)
    (g : cone t) (p : t 0 ≠ 0) (x : Divided.width l ≤ 4*n) :
    sample w (coeff w c l) r = 0 := by
  have v' := v.trans_le a
  have h' := (Nat.le_mul_of_pos_right N j).trans z
  have b' := (count_bound v' h h' f).trans (Real.exp_le_exp.mpr
    (show 4*(U:ℝ) ≤ 16*U by linarith [Nat.cast_nonneg (α:=ℝ) U]))
  exact read v a h (v'.trans_le h') u e q y b' (coeff_bound s v' h z y x)
    (weighted s x) g p

end Sheets
end Kummer
end FeedbackProof
end
