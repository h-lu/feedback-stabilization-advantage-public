module

public import FeedbackRates.Proofs.RotorBounds

/-!
# One-variable Taylor approximation with a rotating row and column

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

namespace Layout

variable {x : ℝ} {P : ℤ[X]}

theorem identity (F : Layout N n b d) (pn : 0 < n) (p : 0 < N) (u : x ≠ 0)
    (f : ℂ[X]) (i j : Fin N) :
    f.eval (raw n i j) * F.entry x i j - f.eval (F.sample x i j) * F.entry x i j =
      -(reg (n*x) / n) * (divided f (F.sample x i j)).eval (raw n i j) *
        regular (angle (n*x) (F.row i) (F.col j)) := by
  have h := Sieve.point p pn (mul_ne_zero (Nat.cast_ne_zero.mpr pn.ne') u)
    (F.row i) (F.col j) (F.coord x i j) f
  rw [show arg n (F.row i).val ((j.val:ℂ) + (F.row i).val - i.val) =
      raw n i j by unfold raw arg; ring] at h
  exact h

theorem approx (F : Layout N n b d) (pn : 0 < n) (p : 0 < N) (v : N = n*b)
    (u : x ≠ 0) (g : good n b x E δ) (h : Ready b x E L P)
    (e : 0 ≤ E)
    (tail : ∀ z : ℂ, ‖z‖ ≤ radius δ → ‖regular z - partialSum k z‖ ≤ E*ε)
    (i a : Fin N) :
    ∃ Q : ℂ[X], Q.natDegree ≤ k+L ∧ ∀ j, F.color j = F.color a → j ∉ F.bad δ →
      ‖F.term x P False i j - F.term x P True i j - Q.eval (j.val:ℂ)‖ ≤ E^4*ε := by
  let y := F.sample x i a
  let u₀ := (i.val:ℂ)/n
  let u₁ := (-1:ℂ)/n
  let v₀ := theta*((n:ℂ)*y-i.val)/N
  let v₁ := theta/(N:ℂ)
  let Q := (divided (lift P) y).comp (C u₀ + C u₁*X)
  refine ⟨C (-(reg (n*x)/n)) * (Q * series k v₀ v₁),
    (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_),fun j b r => ?_⟩
  · rw [add_comm k]
    exact Nat.add_le_add ((substitute _ _ _).trans
      ((Sieve.degree ..).trans h.deg')) (series_degree ..)
  have m : F.sample x i j = y := by unfold sample; rw [F.equal i j a b]; rfl
  have l : u₀ + u₁*j.val = raw n i j := by dsimp [u₀,u₁,raw,arg]; ring
  have w : v₀ + v₁*j.val = angle (n*x) (F.row i) (F.col j) := by
    have y' := F.coord x i j
    change _ = _ + (n:ℂ) * F.sample x i j at y'
    rw [m] at y'
    dsimp [v₀,v₁,angle]
    rw [show ((F.col j).val:ℂ) = _ from eq_sub_of_add_eq y']
    have := theta_ne
    have : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
    field_simp
    ring
  have z : F.col j ∉ boundary N δ :=
    fun s => r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩)
  have A := tail _ (reverse_angle (F.row i) _ z p (v.symm ▸ g.2.2))
  have B := h.quotient _ (F.mem i a) _ (raw_le pn v i j)
  simp only [term,ite_false,ite_true]
  rw [F.identity pn p u,m,eval_mul,eval_C,eval_mul,series_eval,w]
  simp only [Q,eval_comp,eval_add,eval_mul,eval_C,eval_X,l]
  rw [← mul_assoc,← mul_sub,norm_mul,norm_mul,norm_neg]
  exact (mul_le_mul (mul_le_mul g.2.1 B (norm_nonneg _) (by positivity))
    A (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Layout

end Kummer.Clock.Rotor
end FeedbackProof
end
