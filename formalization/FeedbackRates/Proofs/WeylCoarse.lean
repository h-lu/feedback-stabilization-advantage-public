module

public import FeedbackRates.Proofs.WeylSpectrum

/-!
# Eliminating fine radical labels without dropping the boundary modes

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

def carry (n k : ℕ) (z a : A) := dualCol n z *
  diagonal (fun i : Fin n => if i.val+k < n then 1 else a⁻¹) * basisRow n z

theorem carry_formula (u : IsPrimitiveRoot z n) (p : 0 < n)
    (v : w ≠ 0) (e : k ≤ n) :
    commute n z w (z^k) = w^k • carry n k z (w^n) := by
  rw [diagonalize u p,carry,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul]
  have f : symbol (n:=n) w k = w^k •
      (fun i : Fin n => if i.val+k < n then 1 else (w^n)⁻¹) :=
    funext fun i => symbol_eq v e i
  rw [f]

theorem carry_inverse (u : IsPrimitiveRoot z n) (p : 0 < n)
    (v : a ≠ 0) (k : ℕ) :
    carry n k z a * carry n k z a⁻¹ = 1 := by
  rw [carry,carry]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basisRow n z),dual u p,Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _),Matrix.diagonal_mul_diagonal]
  have b (i : Fin n) : (if i.val+k < n then (1:A) else a⁻¹) *
      (if i.val+k < n then 1 else a⁻¹⁻¹) = 1 := by
    split
    · simp
    simp [v]
  simp only [b,Matrix.diagonal_one,Matrix.one_mul]
  exact mul_eq_one_comm.mp (dual u p)

theorem carry_rank (u : IsPrimitiveRoot z n) (p : 0 < n) (v : a ≠ 0)
    (s : b ≠ 0) (k : ℕ) : (b • carry n k z a).rank = n := by
  have f := rank_mul_le_left (b • carry n k z a) (carry n k z a⁻¹)
  rw [Matrix.smul_mul,carry_inverse u p v] at f
  exact le_antisymm ((rank_le_card_width _).trans (Fintype.card_fin _).le)
    ((rank_constant s n).ge.trans f)

theorem coarse (u : IsPrimitiveRoot z N) (p : 0 < N) (e : n*k=N)
    (v : w ≠ 0) (s : a ≠ 0) (b : a^N = w^N) :
    (commute N z a (z^k) - commute N z w (z^k)).rank =
      if a^k = w^k then 0 else N := by
  classical
  have t : k ≤ N := Nat.le_of_dvd p ⟨n,by rw [← e,mul_comm]⟩
  rw [carry_formula u p s t,carry_formula u p v t,b,← sub_smul]
  split
  · rename_i h
    rw [h,sub_self,zero_smul,Matrix.rank_zero]
  rename_i h
  exact carry_rank u p (pow_ne_zero N v) (sub_ne_zero.mpr h) k

end Weyl

end Clock

end Kummer
end FeedbackProof
end
