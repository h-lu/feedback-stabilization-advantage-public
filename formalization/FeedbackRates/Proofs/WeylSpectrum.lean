module

public import FeedbackRates.Proofs.WeylRanks

/-!
# A simultaneous two-value spectral formula and the carry projector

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

def next (k : ℕ) (i : Fin n) : Fin n := ⟨(i.val+k)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem row_shift (u : IsPrimitiveRoot z n) (k : ℕ) (i j : Fin n) :
    (basisRow n z * power n (z^k)) i j = basisRow n z (next k i) j := by
  rw [power,Matrix.mul_diagonal]
  simp only [basisRow,of_apply,next]
  rw [← mul_pow,← pow_add]
  congr 1
  simpa only [← u.eq_orderOf] using (pow_mod_orderOf z (i.val+k)).symm

theorem shift_through (u : IsPrimitiveRoot z n) (k : ℕ)
    (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    (basisRow n z * power n (z^k) * M) i j = (basisRow n z * M) (next k i) j := by
  simp only [Matrix.mul_apply (M:=basisRow n z * _),row_shift u]
  rfl

theorem row_cyclic (u : IsPrimitiveRoot z n) (p : 0 < n) (a : A) :
    basisRow n z * cyclic n z a = power n a * basisRow n z := by
  rw [decompose,← Matrix.mul_assoc,← Matrix.mul_assoc,dual u p,Matrix.one_mul]
  rfl

def symbol (w : A) (k : ℕ) (i : Fin n) :=
  (w⁻¹)^i.val * w^(next k i).val

theorem spectrum (u : IsPrimitiveRoot z n) (p : 0 < n) (w : A) (k : ℕ) :
    basisRow n z * commute n z w (z^k) =
      diagonal (symbol (n:=n) w k) * basisRow n z := by
  rw [commute,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    row_cyclic u p,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_assoc (basisRow n z),← Matrix.mul_assoc (basisRow n z * _)]
  apply Matrix.ext
  intro i j
  rw [power,Matrix.diagonal_mul,Matrix.diagonal_mul,show power n (z^k)⁻¹ = diagonal (fun i : Fin n => ((z^k)⁻¹)^i.val) from rfl,Matrix.mul_diagonal,
    shift_through u,row_cyclic u p,power,Matrix.diagonal_mul,← row_shift u,power,
    Matrix.mul_diagonal,inv_pow]
  rw [symbol]
  rw [inv_pow,mul_assoc (w^(next k i).val),mul_assoc (basisRow n z i j),
    mul_inv_cancel₀ (pow_ne_zero j.val (pow_ne_zero k (u.ne_zero p.ne'))),mul_one,mul_assoc,inv_pow]

theorem diagonalize (u : IsPrimitiveRoot z n) (p : 0 < n) (w : A) (k : ℕ) :
    commute n z w (z^k) =
      dualCol n z * diagonal (symbol (n:=n) w k) * basisRow n z := by
  rw [Matrix.mul_assoc,← spectrum u p,← Matrix.mul_assoc,
    mul_eq_one_comm.mp (dual u p),Matrix.one_mul]

theorem symbol_eq (v : w ≠ 0) {k : ℕ} (b : k ≤ n) (i : Fin n) :
    symbol w k i = w^k * (if i.val+k < n then 1 else (w^n)⁻¹) := by
  rw [symbol,inv_pow,show (next k i).val = (i.val+k)%n from rfl]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h,pow_add]
    field_simp
  rename_i h
  have e : (i.val+k)%n+n=i.val+k := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  apply (mul_left_inj' (pow_ne_zero n v)).mp
  rw [mul_assoc,← pow_add,e,pow_add]
  field_simp

end Weyl

end Clock

end Kummer
end FeedbackProof
end
