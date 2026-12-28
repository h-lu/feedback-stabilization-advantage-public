module

public import FeedbackRates.Proofs.SpectralFrame

/-!
# Minor estimates in an orthogonal eigenbasis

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

namespace Window
variable {X : Type}

open Matrix Estimate
variable [Fintype X] [DecidableEq X] {C B Y : ℝ}

def present {R : Type} [Zero R] [One R] (M : Matrix X X R) : Matrix X (X ⊕ X) R :=
  Matrix.of fun i => Sum.elim ((1 : Matrix X X R) i) (M i)

instance chosen_identity (M : Matrix X X A) : Nonempty (Choice (present M)) := by
  refine ⟨⟨Function.Embedding.inl,?_⟩⟩
  change (1 : Matrix X X A).det ≠ 0
  rw [det_one]
  exact one_ne_zero

omit [Fintype X] in
theorem present_denom {M : Matrix X X A} (h : denominator M B) :
    denominator (present M) B := by
  obtain ⟨q,p,l,k⟩ := h
  refine ⟨q,p,l,fun i j => ?_⟩
  cases j with
  | inr j => exact k i j
  | inl j =>
    change IsIntegral ℤ ((q : A) * (1 : Matrix X X A) i j)
    rw [Matrix.one_apply]
    split
    · rw [mul_one]; exact isIntegral_natCast _
    rw [mul_zero]
    exact isIntegral_zero

omit [Fintype X] in
theorem present_galois (M : Matrix X X A) (g : G) :
    conjugate (present M) g = present (conjugate M g) := by
  ext i j
  cases j with
  | inr j => rfl
  | inl j =>
    change ((1 : Matrix X X A).map (included g)) i j = (1 : Matrix X X ℂ) i j
    rw [Matrix.map_one _ (map_zero _) (map_one _)]

def balanced (V : Matrix X X ℂ) (Y : ℝ) : Prop :=
  V * Vᴴ = (exp (2*Y) : ℂ) • (1 : Matrix X X ℂ)

variable {V M : Matrix X X ℂ} {a : X → ℂ}

theorem balanced.volume_eq (h : balanced V Y) :
    ‖V.det‖ = exp (Fintype.card X * Y) := by
  suffices w : ‖V.det‖^2 = (exp (Fintype.card X * Y))^2 by
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp w
  change V * Vᴴ = _ at h
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def,
    ← det_conjTranspose,← det_mul,h,det_smul,det_one,mul_one,
    ← Complex.ofReal_pow,← Real.exp_nat_mul,sq,← Real.exp_add]
  congr 2
  ring

theorem balanced.row_eq (h : balanced V Y) (i : X) : energy (V.row i) = exp (2*Y) := by
  apply Complex.ofReal_injective
  rw [show (energy (V.row i) : ℂ) = (V * Vᴴ) i i by
        simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
          energy,Complex.normSq_eq_norm_sq,Complex.ofReal_sum,Matrix.row],
    h,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

theorem combined_energy (h : V * M = diagonal a * V) (i : X) :
    energy ((V * present M).row i) = (1+‖a i‖^2) * energy (V.row i) := by
  have p (j : X) : (V * present M) i (.inl j) = V i j :=
    show (V * (1: Matrix X X ℂ)) i j = _ by rw [Matrix.mul_one]
  have q (j : X) : (V * present M) i (.inr j) = a i * V i j :=
    show (V * M) i j = _ by rw [h,Matrix.diagonal_mul]
  rw [add_mul,one_mul,← energy_mul]
  simp only [energy,Fintype.sum_sum_type,Matrix.row,p,q]

theorem combined_le (h : V * M = diagonal a * V) (e : balanced V Y)
    (w : X → ℝ) (p : ∀ i, 0 ≤ w i) (b : ∀ i, ‖a i‖ ≤ exp (w i)) (i : X) :
    energy ((V * present M).row i) ≤ exp (2*(Y + (log 2 + w i))) := by
  rw [combined_energy h,e.row_eq,mul_comm,mul_add 2 Y,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have l := Real.one_le_exp (p i)
  have t := pow_le_pow_left₀ (norm_nonneg _) (b i) 2
  rw [two_mul,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num)]
  nlinarith

theorem combined_bound (h : V * M = diagonal a * V) (e : balanced V Y)
    (w : X → ℝ) (p : ∀ i, 0 ≤ w i) (b : ∀ i, ‖a i‖ ≤ exp (w i)) (c : X ↪ X ⊕ X) :
    ‖((present M).submatrix id c).det‖ ≤ exp (∑ i, (log 2 + w i)) := by
  have k := volume (M:=(V * present M).submatrix id c) (fun i => Y + (log 2 + w i))
    (fun i => (energy_restriction _ id c i).trans (combined_le h e w p b _))
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,det_mul,
    norm_mul,e.volume_eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Real.exp_add] at k
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp k

end Window

end Kummer
end FeedbackProof
end
