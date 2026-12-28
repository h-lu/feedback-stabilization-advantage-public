module

public import FeedbackRates.Proofs.ClockEstimate

/-!
# The exact boundary rank for a cyclic translate of a character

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

variable {L : Type} [Field L] {Z W : L}

def power (n : ℕ) (u : L) := diagonal (fun i : Fin n => u^i.val)

theorem kernel_difference (a : Z^n = 1) (i j : Fin n) :
    cyclic n Z W i j * ((Z^i.val)⁻¹ * W * Z^j.val - 1) = (W^n-1)/n := by
  rw [cyclic,of_apply,← Finset.sum_div,div_mul_eq_mul_div,
    Fin.sum_univ_eq_sum_range (fun k => ((Z^i.val)⁻¹ * W * Z^j.val)^k) n,geom_sum_mul,
    mul_pow,mul_pow,inv_pow,pow_right_comm Z i.val,pow_right_comm Z j.val,a,one_pow,
    one_pow,inv_one,one_mul,mul_one]

def differenceField (n : ℕ) (Z W : L) (k : ℕ) := Matrix.of fun i j : Fin n =>
  cyclic n Z W i j * (W^k * (Z^k)^j.val - (Z^k)^i.val)

theorem displacement (a : Z^n = 1) (p : 0 < n) (k : ℕ) (i j : Fin n) :
    differenceField n Z W k i j =
      ∑ l : Fin k, ((W^n-1)/(n:L) * (Z^i.val)^k * ((Z^i.val)⁻¹*W)^l.val) *
        (Z^j.val)^l.val := by
  have hz : Z ≠ 0 := fun h => zero_ne_one ((zero_pow p.ne').symm.trans (h ▸ a))
  let x := (Z^i.val)⁻¹*W*Z^j.val
  have e : W^k * (Z^k)^j.val - (Z^k)^i.val = (Z^i.val)^k * (x^k-1) := by
    rw [mul_sub,← mul_pow]
    have u : Z^i.val*x = W*Z^j.val := by
      dsimp [x]
      field_simp
    rw [u,mul_pow,pow_right_comm Z k j.val,pow_right_comm Z k i.val,mul_one]
  rw [differenceField,of_apply,e,← geom_sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun m => x^m) k]
  have b : cyclic n Z W i j * (x-1) = (W^n-1)/n := kernel_difference a i j
  rw [show cyclic n Z W i j * ((Z^i.val)^k * ((∑ l : Fin k, x^l.val) * (x-1))) =
      (cyclic n Z W i j * (x-1)) * (Z^i.val)^k * (∑ l : Fin k, x^l.val) by ring,
      b,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show x^l.val = ((Z^i.val)⁻¹*W)^l.val * (Z^j.val)^l.val from mul_pow _ _ _]
  ring

theorem boundary_rank (a : Z^n = 1) (p : 0 < n) (W : L) (k : ℕ) :
    (W^k • (cyclic n Z W * power n (Z^k)) - power n (Z^k) * cyclic n Z W).rank ≤ k := by
  apply le_trans _ (Fintype.card_fin k).le
  apply sum_rank (τ:=Fin k)
    (fun i l => (W^n-1)/(n:L) * (Z^i.val)^k * ((Z^i.val)⁻¹*W)^l.val)
    (fun l j => (Z^j.val)^l.val)
  intro i j
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,power,Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  exact (show _ = differenceField n Z W k i j by rw [differenceField,of_apply]; ring).trans
    (displacement a p k i j)

end Weyl

end Clock

end Kummer
end FeedbackProof
end
