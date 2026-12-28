module

public import FeedbackRates.Proofs.HermiteError
public import FeedbackRates.Proofs.ClusterCriterion

/-!
# Polynomial presentations over a single transcendental parameter

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
abbrev Fiber (r : ℕ) := Fin (r+1)
abbrev Block (r : ℕ) := Matrix (Fiber r) (Fiber r) ℤ[X]

/-- The weights are a rational function basis in a finite algebraic extension. -/
structure Frame (r : ℕ) (x : ℝ) where
  w : Fiber r → ℂ
  unit : w 0 = 1
  free : ∀ z : Fiber r → ℤ[X], (∑ i, w i * aeval (x:ℂ) (z i)) = 0 → ∀ i, z i = 0

def acts (f : Frame r x) (P : Block r) (z : ℂ) : Prop :=
  f.w ᵥ* value P x = z • f.w

variable {f : Frame r x} {P Q : Block r} {z t : ℂ}

theorem acts.read (a : acts f P z) (j : Fiber r) :
    ∑ i, f.w i * aeval (x:ℂ) (P i j) = z * f.w j := congrFun a j

theorem acts.add (a : acts f P z) (b : acts f Q t) : acts f (P+Q) (z+t) := by
  have e : value (P+Q) x = value P x + value Q x := by ext; simp [value]
  unfold acts
  rw [e,vecMul_add,a,b,add_smul]

theorem acts.mul (a : acts f P z) (b : acts f Q t) : acts f (P*Q) (z*t) := by
  have e : value (P*Q) x = value P x * value Q x := by
    ext; simp [value,Matrix.mul_apply]
  unfold acts
  rw [e,← vecMul_vecMul,a,smul_vecMul,b,mul_smul]

theorem acts.scalar (f : Frame r x) (p : ℤ[X]) :
    acts f (Matrix.scalar _ p) (aeval (x:ℂ) p) := by
  have e : value (Matrix.scalar (Fiber r) p) x =
      (aeval (x:ℂ) p) • (1 : Matrix (Fiber r) (Fiber r) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [value,scalar_apply,h]
  rw [acts,e,vecMul_smul,vecMul_one]

theorem acts.times (a : acts f P z) (v : ℤ) : acts f (C v • P) ((v:ℂ)*z) := by
  have e : value (C v • P) x = (v:ℂ) • value P x := by ext; simp [value]
  unfold acts
  rw [e,vecMul_smul,a,mul_smul]

theorem acts.powers (a : acts f P z) (j : ℕ) : acts f (P^j) (z^j) := by
  induction j with
  | zero => simpa using acts.scalar f 1
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul a

def unfoldBlocks (F : ι → κ → Block r) :
    Matrix (ι × Fiber r) (κ × Fiber r) ℤ[X] :=
  Matrix.of fun i j => F i.1 j.1 i.2 j.2
end Hermite
end LogMatrix
end FeedbackProof
end
