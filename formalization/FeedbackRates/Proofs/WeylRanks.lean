module

public import FeedbackRates.Proofs.WeylFinite

/-!
# Sharpness from the two complementary frequencies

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

theorem rank_add_A {ι κ : Type} [Fintype ι] [Fintype κ] (M N : Matrix ι κ A) :
    (M+N).rank ≤ M.rank + N.rank := by
  obtain ⟨a,b,h⟩ := factors M
  obtain ⟨c,d,g⟩ := factors N
  refine le_trans (sum_rank (τ:=Fin M.rank ⊕ Fin N.rank)
    (fun i => Sum.elim (a i) (c i)) (Sum.elim b d) ?_) (by simp)
  intro i j
  rw [Matrix.add_apply,h,g,Fintype.sum_sum_type]
  rfl

theorem inverse_power {L : Type} [Field L] {Z : L} (a : Z ≠ 0) (n : ℕ) :
    power n Z * power n Z⁻¹ = 1 := by
  rw [power,power,Matrix.diagonal_mul_diagonal]
  simp only [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ a),Matrix.diagonal_one]

def commute (n : ℕ) (z w a : A) :=
  cyclic n z w⁻¹ * power n a * cyclic n z w * power n a⁻¹

def unit (n : ℕ) (s : A) := s • (1 : Matrix (Fin n) (Fin n) A)

theorem rank_high (p : 0 < n) (a : IsPrimitiveRoot z n) (v : w ≠ 0) (k : ℕ) :
    (unit n (w^k) - commute n z w (z^k)).rank ≤ k := by
  have h := boundary_rank a.pow_eq_one p w k
  have b := (rank_mul_le_right (cyclic n z w⁻¹) _).trans h
  have e := (rank_mul_le_left _ (power n (z^k)⁻¹)).trans b
  rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,invert a p v,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,inverse_power (pow_ne_zero k (a.ne_zero p.ne'))] at e
  exact e

theorem rank_low (p : 0 < n) (a : IsPrimitiveRoot z n) (v : w ≠ 0) {k l : ℕ}
    (e : k+l=n) : (w^l • commute n z w (z^k) - unit n 1).rank ≤ l := by
  have b := pow_ne_zero k (a.ne_zero p.ne')
  have f : z^l = (z^k)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,add_comm,e,a.pow_eq_one]
  have h := boundary_rank a.pow_eq_one p w l
  rw [f] at h
  have r := (rank_mul_le_right (cyclic n z w⁻¹ * power n (z^k)) _).trans h
  rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (cyclic n z w⁻¹) (power n (z^k)) (power n (z^k)⁻¹),inverse_power b,Matrix.mul_one,
    invert a p v] at r
  rw [unit,one_smul]
  exact r

theorem rank_constant (v : w ≠ 0) (n : ℕ) : (unit n w).rank = n := by
  have b : w⁻¹ • unit n w = (1 : Matrix (Fin n) (Fin n) A) := inv_smul_smul₀ v _
  apply le_antisymm ((rank_le_card_width _).trans (Fintype.card_fin _).le)
  have h := scale_le w⁻¹ (unit n w)
  rwa [b,Matrix.rank_one,Fintype.card_fin] at h

theorem sharp (p : 0 < n) (a : IsPrimitiveRoot z n) (v : w ≠ 0) (u : w^n ≠ 1)
    {k l : ℕ} (e : k+l=n) :
    (unit n (w^k) - commute n z w (z^k)).rank = k ∧
    (w^l • commute n z w (z^k) - unit n 1).rank = l := by
  let V := commute n z w (z^k)
  let X := unit n (w^k) - V
  let Y := w^l • V - unit n 1
  have h : w^l • X + Y = unit n (w^n-1) := by
    dsimp only [X,Y,unit]
    rw [smul_sub,sub_add_sub_cancel,smul_smul,← pow_add,add_comm l k,e,sub_smul]
  have t := (rank_add_A (w^l • X) Y).trans
    (Nat.add_le_add_right (scale_le _ _) Y.rank)
  rw [h,rank_constant (sub_ne_zero.mpr u)] at t
  have i : X.rank ≤ k := rank_high p a v k
  have j : Y.rank ≤ l := rank_low p a v e
  change X.rank = k ∧ Y.rank = l
  omega

end Weyl

end Clock

end Kummer
end FeedbackProof
end
