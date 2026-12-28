module

public import FeedbackRates.Proofs.SieveChoose

/-!
# Multiplication and size bounds with a common precision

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

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}
variable {E : ℝ} {e : ι → Bool} {Z : Matrix (Fin N) (Fin N) A}

structure Report (c : Fin N) (L : ℕ) (S : Set (Fin N)) (E ε : ℝ)
    (M : Matrix (Fin N) (Fin N) ℂ) (α : ℂ) (d : ℕ) : Prop where
  matrix : limitOn M (E^d)
  scalar : ‖α‖ ≤ E^d
  error : acts (digit c) L S M α (E^d*ε)

theorem mprice (a : 2 ≤ E) (v : (N:ℝ) ≤ E)
    (x : limitOn M (E^m)) (y : limitOn U (E^d)) :
    limitOn (M*U) (E^(m+d+2)) := by
  have t : 0 ≤ E := by linarith
  refine (x.mul y (by positivity)).mono ?_
  rw [pow_add,pow_add]
  exact le_trans (mul_le_mul_of_nonneg_right
    (v.trans (le_self_pow₀ (by linarith) (by norm_num : (2:ℕ) ≠ 0))) (by positivity))
    (mul_comm ..).le

theorem Report.mul (x : Report c L S E ε M α m) (y : Report c L S E ε U β d)
    (a : 2 ≤ E) (v : (N:ℝ) ≤ E) (f : 0 ≤ ε) :
    Report c L S E ε (M*U) (α*β) (m+d+2) := by
  have b : 1 ≤ E := by linarith
  have t := zero_le_one.trans b
  refine ⟨mprice a v x.matrix y.matrix,?_,(x.error.mul y.error x.matrix).mono le_rfl ?_⟩
  · rw [norm_mul,pow_add]
    rw [pow_add]
    exact (mul_le_mul x.scalar y.scalar (norm_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ b))
  calc
    _ ≤ E*(E^m*(E^d*ε)) + E^d*(E^m*ε) := by gcongr; exact y.scalar
    _ = (E+1)*(E^m*E^d*ε) := by ring
    _ ≤ E^2*(E^m*E^d*ε) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    _ = E^(m+d+2)*ε := by rw [pow_add,pow_add]; ring

theorem sum_price (v : (Fintype.card τ:ℝ) ≤ E) (a : 0 ≤ E)
    {M : τ → Matrix (Fin N) (Fin N) ℂ} (f : ∀ i, limitOn (M i) (E^m)) :
    limitOn (∑ i, M i) (E^(m+1)) := by
  intro i j
  rw [Matrix.sum_apply,pow_succ]
  refine (norm_sum_le ..).trans
    ((Finset.sum_le_card_nsmul _ _ (E^m) (fun k _ => f k i j)).trans ?_)
  rw [Finset.card_univ,nsmul_eq_mul,mul_comm (E^m)]
  exact mul_le_mul_of_nonneg_right v (by positivity)

theorem sum_error (v : (Fintype.card τ:ℝ) ≤ E) (a : 0 ≤ E) (f : 0 ≤ ε)
    {M : τ → Matrix (Fin N) (Fin N) ℂ} {α : τ → ℂ}
    (h : ∀ i, acts (digit c) L S (M i) (α i) (E^m*ε)) :
    acts (digit c) L S (∑ i, M i) (∑ i, α i) (E^(m+1)*ε) := by
  refine (acts.sum h).mono le_rfl ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ,mul_comm _ E,mul_assoc]
  exact mul_le_mul_of_nonneg_right v (by positivity)

end Sieve
end Clock

end Kummer
end FeedbackProof
end
