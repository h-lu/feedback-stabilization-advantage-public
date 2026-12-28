module

public import FeedbackRates.Proofs.PhasesValue

/-!
# The conjugate product lower bound and the weighted inequality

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

theorem lower (a : marked b f r) (u : IsPrimitiveRoot z b) (e : acts z r g)
    (p : Estimate.cost f B) (h : ∀ i j, v i j ≤ d*b)
    (s : Function.Injective (label b ∘ v)) (w : ∃ i, c i ≠ 0) :
    1 ≤ exp (d*B) ^ Fintype.card (ρ → Fin b) *
      ∏ h, ‖evalExp (phaseTable z (label b ∘ v)) c (pairing b f ∘ v) h‖ := by
  obtain ⟨m,l,j,k⟩ := clear (c := c) a p h
  have nz : value v r c ≠ 0 := nonzero a ⟨z,u,fun i => ⟨g i,e i⟩⟩ s w
  have fixed : ∀ g ∈ pins r, g (m * value v r c) = m * value v r c := by
    intro y q
    simp only [map_mul,map_natCast,value,map_sum,map_intCast,fixed_product q]
  have r0 := product_orbit a u e fixed k (mul_ne_zero (Nat.cast_ne_zero.mpr l.ne') nz)
  simp only [map_mul,map_natCast,norm_mul,Complex.norm_natCast,orbit_value a u e,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at r0
  exact r0.trans <| mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

variable {o : (ρ → Fin b) → ℕ}

theorem estimate (a : marked b f r) (u : IsPrimitiveRoot z b) (e : acts z r g)
    (p : Estimate.cost f B) (hp : 0 < d*B) (h : ∀ i j, v i j ≤ d*b)
    (s : Function.Injective (label b ∘ v)) (w : ∃ i, c i ≠ 0)
    (l : vanish (phaseTable z (label b ∘ v)) c (pairing b f ∘ v) o) :
    (∏ h, gain (d*B) (o h))^2 ≤
      ((2 * exp (3*(d*B)))^2 * mass c) ^ Fintype.card (ρ → Fin b) := by
  classical
  exact gain_product (orthogonal u (NeZero.pos b) s) hp
    (fun i => pair_bound (NeZero.pos b) p (h i)) l w (lower a u e p h s w)

end Phases
end Kummer
end FeedbackProof
end
