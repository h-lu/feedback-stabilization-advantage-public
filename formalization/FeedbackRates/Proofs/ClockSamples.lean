module

public import FeedbackRates.Proofs.ClockPairHeight

/-!
# Large finite grids of distinct restrictions to all squared radicals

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

variable {f τ : G} {Z W : Matrix (Fin n) (Fin n) A}

abbrev Samples (ι : Type) (D n : ℕ) := ι → Fin (n/(2*D))

structure Family (H : Subgroup G) (n D : ℕ) (r : ι → A) where
  atIndex : Samples ι D n → G
  belongs : ∀ i, atIndex i ∈ H
  fixes : ∀ i, cycl n (atIndex i)
  unique : ∀ i j, (∀ k, atIndex i (r k ^ 2) = atIndex j (r k ^ 2)) → i = j

theorem sample_card [Fintype ι] [DecidableEq ι] : Fintype.card (Samples ι D n) =
    (n / (2*D))^(Fintype.card ι) := by simp [Samples]

theorem distinct_family (a : 0 < D) (p : 0 < n) (u : marked n t r)
    (v : ∀ h : ι → ℕ, realizes H n r (fun i => D*h i)) :
    Nonempty (Family H n D r) := by
  choose F h d y using fun i : Samples ι D n => v (fun j => (i j).val)
  refine ⟨F,h,d,fun i j w => ?_⟩
  have l (i : Samples ι D n) (k : ι) : D*(i k).val*2 < n := by
    rw [show D*(i k).val*2 = (i k).val * (2*D) by ring]
    have f := Nat.div_mul_le_self n (2*D)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (i k).isLt (by positivity)) f
  funext k
  have b := congrArg (fun z : A => (z:ℂ)) (w k)
  simp only [map_pow,IntermediateField.coe_pow,y,mul_pow,← pow_mul] at b
  have ne : (r k:ℂ) ≠ 0 := by rw [(u k).2]; simp
  have c := (is_primitive p).pow_inj (l i k) (l j k) (mul_right_cancel₀ (pow_ne_zero 2 ne) b)
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left a (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) c))

theorem family [H.FiniteIndex] [Fintype ι] (p : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) :
    ∃ D : ℕ, 0 < D ∧ ∀ {n : ℕ}, 0 < n → ∀ {r : ι → A},
      marked n t r → Nonempty (Family H n D r) := by
  obtain ⟨D,b,e⟩ := stable p u H
  exact ⟨D,b,fun {_} a _ w => distinct_family b a w (e a w)⟩

namespace Family

variable (F : Family H n D r)

def move (i j : Samples ι D n) := F.atIndex i * (F.atIndex j)⁻¹

theorem member (i j : Samples ι D n) : F.move i j ∈ H :=
  H.mul_mem (F.belongs _) (H.inv_mem (F.belongs _))

theorem preserves (i j : Samples ι D n) : cycl n (F.move i j) := by
  intro z e
  have w := F.fixes j z e
  rw [move,AlgEquiv.mul_apply,show (F.atIndex j)⁻¹ z = z from
    (F.atIndex j).symm_apply_eq.mpr w.symm,F.fixes i z e]

theorem square (u : marked n t r) (i j : Samples ι D n) :
    (∀ k, F.move i j (r k^2) = r k^2) ↔ i = j := by
  constructor
  · intro a
    apply F.unique
    intro k
    have e := mult_radical ((u k).1.pow 2) (F.preserves i j) (F.atIndex j)
    rw [move,mul_assoc,inv_mul_cancel,mul_one] at e
    rw [e,← move,a,← phase_eq]
  rintro rfl k
  rw [move,mul_inv_cancel]
  rfl

end Family

end Clock

end Kummer
end FeedbackProof
end
