module

public import FeedbackRates.Proofs.SheetsTaylor

/-!
# Uniform cost for every root order up to a common cutoff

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

def funded (B : ℝ) (N C : ℕ) := (N:ℝ)^3 * (B+8) ≤ C

theorem room (v : 0 < b) (l : b ≤ T) :
    T ≤ (T / b + 1) * b ∧ (T / b + 1) * b ≤ 2*T := by
  refine ⟨by rw [mul_comm]; exact (Nat.lt_mul_div_succ T v).le,?_⟩
  rw [add_mul,one_mul,two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self T b) l

theorem budget (q : funded B N C) (e : 0 ≤ B)
    (v : 0 < b) (a : b ≤ N) (p : 0 < T) (s : b*U ≤ T) (l : d*b ≤ 2*T) :
    (b:ℝ)^4 * (4*(16*U)+(2+exp 1)*((d:ℝ)*B)) < 1*(↑(12*C*T:ℕ):ℝ) := by
  have u : (b:ℝ)*U ≤ T := by exact_mod_cast s
  have y : (d:ℝ)*b ≤ 2*T := by exact_mod_cast l
  have w : 2+exp 1 ≤ 6 := by
    have a₁ : exp 1 ≤ 4 := by simpa using (two_bounds 1).1
    linarith
  have x : (b:ℝ)^3*(B+8) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show (b:ℝ) ≤ N by exact_mod_cast a) 3) (by positivity)) q
  have k : (b:ℝ)*(4*(16*U)+(2+exp 1)*((d:ℝ)*B)) < 12*T*(B+8) := by
    linarith only [u,Nat.cast_pos (α:=ℝ) |>.mpr p,mul_le_mul_of_nonneg_right w
      (show 0 ≤ (b:ℝ)*d*B by positivity),mul_le_mul_of_nonneg_right y e]
  push_cast
  linarith only [mul_lt_mul_of_pos_left k (show 0 < (b:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right x (show (0:ℝ) ≤ 12*T by positivity)]

theorem read (v : 0 < b) (a : b ≤ N) (h : T = N*U) (p : 0 < U)
    (u : marked b t r) (e : Estimate.cost t B) (q : funded B N C)
    (y : ∀ i, box T (w i)) (num : (Fintype.card ι:ℝ) ≤ exp (16*U))
    (j : ∀ i, |(c i:ℝ)| ≤ exp (16*U))
    (m : moments w (fun i => (c i:ℝ)) (12*C*T))
    (g : cone t) (x : t 0 ≠ 0) : sample w c r = 0 := by
  have d : b*U ≤ T := h.symm ▸ Nat.mul_le_mul_right U a
  have l := (Nat.le_mul_of_pos_right b p).trans d
  obtain ⟨l₁,l₂⟩ := room v l
  exact exact_moments v u e y l₁ num j (by positivity) zero_le_one m g x
    (budget q e.1 v a (v.trans_le l) d l₂)

end Sheets
end Kummer
end FeedbackProof
end
