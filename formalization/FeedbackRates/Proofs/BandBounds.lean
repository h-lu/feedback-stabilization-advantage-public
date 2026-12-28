module

public import FeedbackRates.Proofs.BandProbe

/-!
# Cost and perturbation of diagonal readouts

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

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] [Fintype κ] {Z : Matrix ι κ A} {M P E : Matrix ι κ ℂ}

variable [Fintype X] [DecidableEq X] {f : X → A} {u v : X → ℂ} {g : G}

omit [Fintype ι] [Fintype κ] in
theorem add_denom {W : Matrix ι κ A} (a : denominator Z B) (b : denominator W C) :
    denominator (Z + W) (B+C) := by
  obtain ⟨p,h,e,s⟩ := a
  obtain ⟨q,i,k,t⟩ := b
  refine ⟨p*q,mul_pos h i,?_,fun x y => ?_⟩
  · rw [Nat.cast_mul,Real.exp_add]
    exact mul_le_mul e k (by positivity) (by positivity)
  rw [Nat.cast_mul,Matrix.add_apply,mul_add,mul_assoc,mul_left_comm (p:A) (q:A),mul_assoc]
  exact ((isIntegral_natCast _).mul (s _ _)).add ((isIntegral_natCast _).mul (t _ _))

omit [Fintype ι] in
theorem mul_denom {W : Matrix κ υ A} (a : denominator Z B) (b : denominator W C) :
    denominator (Z * W) (B+C) := by
  obtain ⟨p,h,e,s⟩ := a
  obtain ⟨q,i,k,t⟩ := b
  refine ⟨p*q,mul_pos h i,?_,fun x y => ?_⟩
  · rw [Nat.cast_mul,Real.exp_add]
    exact mul_le_mul e k (by positivity) (by positivity)
  rw [Nat.cast_mul,Matrix.mul_apply,Finset.mul_sum]
  refine IsIntegral.sum _ fun j _ => ?_
  rw [mul_mul_mul_comm]
  exact (s _ _).mul (t _ _)

namespace Probe
variable {P : Probe X ι κ}

def bounded (P : Probe X ι κ) (B : ℝ) :=
  denominator P.base B ∧ denominator P.left B ∧ denominator P.right B ∧
    ∀ g, rows (conjugate P.base g) B ∧ rows (conjugate P.left g) B ∧
      nonexpanding (conjugate P.right g)

omit [Fintype ι] in
theorem bounded.read (h : bounded P C) (b : denominator (diagonal f) B) :
    denominator (P.apply f) (3*C+B) := by
  rw [show 3*C+B = C+(C+B+C) by ring]
  exact add_denom h.1 (mul_denom (mul_denom h.2.1 b) h.2.2.1)

omit [Fintype ι] in
theorem bounded.view (h : bounded P C) (p : 0 ≤ B) (b : ∀ x, ‖u x‖ ≤ exp B)
    (g : G) : rows (P.view g u) (C+B+1) :=
  ((h.2.2.2 g).1.mono (le_add_of_nonneg_right p)).add
    (passed (h.2.2.2 g).2.1 (h.2.2.2 g).2.2 b)

omit [Fintype ι] in
theorem bounded.close (h : bounded P C) (p : 0 ≤ B)
    (b : ∀ x, ‖u x‖ ≤ exp B) (e : ∀ x, ‖v x-u x‖ ≤ exp (B-K)) (g : G) :
    Band.close (P.view g v) (C+B+1) K (P.view g u).rank := by
  refine ⟨P.view g u,acts (conjugate P.left g) (conjugate P.right g) (v-u),
    ?_,le_rfl,h.view p b g,?_⟩
  · rw [Probe.view,Probe.view,acts,acts,acts,
      show v - u = fun i => v i-u i from rfl,
      ← Matrix.diagonal_sub,Matrix.mul_sub,Matrix.sub_mul,add_assoc,add_sub_cancel]
  exact (passed (h.2.2.2 g).2.1 (h.2.2.2 g).2.2 (f:=v-u) e).mono (by linarith)

end Probe

end Band

end Kummer
end FeedbackProof
end
