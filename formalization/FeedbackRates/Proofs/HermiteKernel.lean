module

public import FeedbackRates.Proofs.ExpZeros
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Confluent exponential kernel and weighted differentiation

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

def jetFactor {R : Type} [CommRing R] (x y : R) (i : ℕ) : ℕ → R
  | 0 => y ^ i
  | j+1 => x * jetFactor x y i j + (i:R) * jetFactor x y (i-1) j
termination_by j => j

def entry (x y : ℝ) (i j : ℕ) := jetFactor x y i j * exp (x*y)

theorem start (x y : ℝ) (i : ℕ) : entry x y i 0 = y ^ i * exp (x*y) := by
  rw [entry,jetFactor]

theorem succ (x y : ℝ) (i j : ℕ) :
    entry x y i (j+1) = x * entry x y i j + (i:ℝ) * entry x y (i-1) j := by
  unfold entry
  rw [jetFactor]
  ring

def total (I : Finset (ι × ℕ)) (u : ι → ℝ) (c : ι × ℕ → ℝ) (j : ℕ) (y : ℝ) :=
  ∑ p ∈ I, c p * entry (u p.1) y p.2 j

theorem derivative (I : Finset (ι × ℕ)) (u : ι → ℝ) (c : ι × ℕ → ℝ) (y : ℝ) :
    HasDerivAt (total I u c 0) (total I u c 1 y) y := by
  apply HasDerivAt.fun_sum
  intro p _
  simp only [succ _ _ _ 0,start]
  convert ((hasDerivAt_pow p.2 y).mul
    ((hasDerivAt_id' y).const_mul (u p.1)).exp).const_mul (c p) using 1
  ring

variable {I : Finset (ι × ℕ)} {u : ι → ℝ} {c : ι × ℕ → ℝ} {S T : Finset ℝ}

def lowers (I : Finset (ι × ℕ)) : Prop :=
  ∀ p ∈ I, 0 < p.2 → (p.1,p.2-1) ∈ I

def topAt (p : ι × ℕ) (I : Finset (ι × ℕ)) : Prop :=
  p ∈ I ∧ ∀ q ∈ I, q.1 = p.1 → q.2 ≤ p.2

theorem lowers.remove [DecidableEq ι] {p : ι × ℕ} (h : lowers I) (t : topAt p I) :
    lowers (I.erase p) := by
  intro q e l
  have m := (Finset.mem_erase.mp e).2
  refine Finset.mem_erase.mpr ⟨?_,h _ m l⟩
  intro z
  have e := congrArg Prod.fst z
  have b := t.2 q m e
  have a : q.2 - 1 = p.2 := congrArg Prod.snd z
  omega
end Hermite
end LogMatrix
end FeedbackProof
end
