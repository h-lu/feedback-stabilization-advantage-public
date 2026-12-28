module

public import FeedbackRates.Proofs.ContactTransfer

/-!
# Integer arrays with a positive transverse order

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


def relation (w : ι → Cell) (c : ι → ℝ) (L R : ℕ) (H : ℝ) :=
  c ≠ 0 ∧ (∀ i, Zval (c i)) ∧ (∀ i, |c i| ≤ exp H) ∧ depth w c L R

theorem choose (b : ∀ i, box T (w i)) (h : 1 ≤ H) (num : (Fintype.card ι:ℝ) ≤ exp H)
    (dp : 0 ≤ A) (hk : ((R:ℝ)+L)*A ≤ K*H)
    (l : 1 ≤ (K:ℝ)) (width : T*(1+(L:ℝ))^2 ≤ exp A)
    (cards : 24*(R*(L*(L*L)))*K < Fintype.card ι) :
    ∃ c, relation w c L R H := by
  let f (j : Fin R × Fin L × Fin L × Fin L) (i : ι) :=
    (w i 3:ℝ)^j.1.val * linear (w i) j.2.2.1.val j.2.2.2.val ^ j.2.1.val
  have a (j i) : Zval (f j i) := by
    unfold f linear
    repeat' first | apply Zval.add | apply Zval.pow | apply Zval.mul | apply Zval.nat
  have u : (T:ℝ) ≤ exp A :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right
      (by positivity)))).trans width
  have y (j i) : |f j i| ≤ exp (K*H) := by
    unfold f
    rw [abs_mul,abs_pow,abs_pow,Nat.abs_cast]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr (b i 3)).trans u) _)
      (pow_le_pow_left₀ (abs_nonneg _) ((sample_size (b i) _ _).trans width) _)
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,← add_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr j.1.isLt.le)
      (Nat.cast_le.mpr j.2.1.isLt.le)) dp).trans hk
  obtain ⟨c,n,z,r,p⟩ := pigeon_exact h num l
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using cards) f a y
  refine ⟨c,n,z,r,fun e m j x y => ?_⟩
  simpa [weight,f,mul_assoc] using p (⟨e,m⟩,j,x,y)

end Contact
end LogMatrix.Patch
end FeedbackProof
end
