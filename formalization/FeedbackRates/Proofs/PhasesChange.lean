module

public import FeedbackRates.Proofs.PhasesMoments

/-!
# Pulling the cyclotomic tests back through an integral change of variables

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

namespace Phases
open Estimate (included energy)
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T J L K : ℕ} {H B Y R : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
open Sheets Estimate
variable [DecidableEq ρ] [NeZero b] {z : A} {g : (ρ → Fin b) → G}
variable {o : (ρ → Fin b) → ℕ} {Q : Shape ρ}

omit [DecidableEq ρ] [NeZero b] in
theorem pull (f : ρ → ℝ) (E : Fin 4 → ρ → ℕ) (w : Cell) (b : ℕ) :
    pairing b f (powers E w) = coordinate (shrink (transform E f) b) w := by
  simp only [pairing,powers,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm,Fin.sum_univ_four]
  simp only [coordinate,shrink,transform,Finset.sum_div,Finset.mul_sum]
  repeat' first | apply congrArg₂ (· + ·) | exact Finset.sum_congr rfl fun i _ => by ring

theorem pull_vanish (u : IsPrimitiveRoot z b) (e : tests (powers E ∘ w) w c o)
    (l : permits Q E) (p : ∀ i, 0 < f i) (y : Q.quad f = 0) :
    vanish (phaseTable z (label b ∘ (powers E ∘ w))) c
      (pairing b f ∘ (powers E ∘ w)) o := by
  obtain ⟨a,h⟩ := substitute l p y
  have n : shrink (transform E f) b 0 ≠ 0 := div_ne_zero h (Nat.cast_ne_zero.mpr (NeZero.ne _))
  rw [show pairing b f ∘ (powers E ∘ w) = coordinate (shrink (transform E f) b) ∘ w
    from funext (fun i => pull _ _ _ _)]
  exact at_cone u e (scale_cone a b) n

theorem combine (a : marked b f r) (r0 : moves r b)
    (p : Estimate.cost f B) (hp : 0 < d*B)
    (l : permits Q E) (pos : ∀ i, 0 < f i) (y : Q.quad f = 0)
    (h : ∀ i j, powers E (w i) j ≤ d*b)
    (s : Function.Injective (label b ∘ (powers E ∘ w))) (w0 : ∃ i, c i ≠ 0)
    (e : tests (powers E ∘ w) w c o) :
    (∏ h, gain (d*B) (o h))^2 ≤
      ((2 * exp (3*(d*B)))^2 * mass c) ^ Fintype.card (ρ → Fin b) := by
  obtain ⟨z,u,r1⟩ := r0
  choose g hg using r1
  exact estimate a u (show acts z r g from hg) p hp h s w0 (pull_vanish u e l pos y)

end Phases
end Kummer
end FeedbackProof
end
