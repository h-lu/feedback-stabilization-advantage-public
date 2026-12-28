module

public import FeedbackRates.Proofs.SheetsOrbit

/-!
# Orthogonality separates the sums with a common vector of residues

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

variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
open Window.Fourier
variable {z : A}
variable [DecidableEq ρ] [NeZero b]

theorem isolate (a : moves r b) (f : relation v r c) (y : ρ → Fin b) :
    ∑ i, (if label b (v i) = y then c i * productAt r (v i) else 0) = 0 := by
  obtain ⟨z,p,g⟩ := a
  have m : (Fintype.card (ρ → Fin b) : A) ≠ 0 := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact_mod_cast (Nat.pow_pos (NeZero.pos b)).ne'
  apply mul_right_cancel₀ m
  have l : ∑ h : ρ → Fin b,
      (∑ i, (c i * productAt r (v i)) * char z (label b (v i)) h) *
        (char z y h)⁻¹ = 0 := by
    exact Finset.sum_eq_zero fun h _ => by rw [orbit p.pow_eq_one g f h,zero_mul]
  simp only [Finset.sum_mul,mul_assoc] at l
  rw [Finset.sum_comm] at l
  simp only [← Finset.mul_sum,orthogonality p] at l
  rw [zero_mul,Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans l
  split <;> simp [*,mul_assoc]

def lowPart (q : ρ → ℚ) (b : ℕ) (u : ρ → ℕ) := productAt q (fun i => u i / b)

omit [DecidableEq ρ] in
theorem split_power (u : ρ → ℕ) (a : ∀ j, r j ^ b = q j) :
    productAt r u = mono r (label b u) * (lowPart q b u:A) := by
  rw [lowPart,productAt,mono,productAt,Rat.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Rat.cast_pow,← a j,← pow_mul,← pow_add]
  congr 1
  exact (Nat.mod_add_div (u j) b).symm

def cut (b : ℕ) [NeZero b] (q : ρ → ℚ) (y : ρ → Fin b) (u : ρ → ℕ) : ℚ :=
  if label b u = y then lowPart q b u else 0

theorem integral_projection (s : moves r b) (u : ∀ j, r j ^ b = q j)
    (d : ∀ j, r j ≠ 0) (e : relation v r c) (y : ρ → Fin b) :
    ∑ i, c i * cut b q y (v i) = 0 := by
  have a : mono r y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (d i)
  apply Rat.cast_injective (α:=A)
  rw [Rat.cast_sum,Rat.cast_zero]
  apply mul_right_cancel₀ a
  rw [Finset.sum_mul,zero_mul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (isolate s e y)
  rw [Rat.cast_mul,Rat.cast_intCast,cut]
  split
  · rename_i x
    rw [split_power _ u,x]
    ring
  simp

theorem read_cut (p : 0 < b) (y : marked b f r) (s : moves r b)
    (k : ∀ j, exp (f j) = q j) (e : sample w c (change E r) = 0) (x : ρ → Fin b) :
    ∑ i, c i * cut b q x (powers E (w i)) = 0 := by
  apply integral_projection s (fun j => Estimate.constant_power p (k j) (y j).2)
    (fun j => (y j).1.1) _ x
  simpa only [sample,combine,relation] using e

end Sheets
end Kummer
end FeedbackProof
end
