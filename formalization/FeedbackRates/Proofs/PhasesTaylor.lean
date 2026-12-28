module

public import FeedbackRates.Proofs.PhasesWeights

/-!
# Expansion of the exponential sum in the Fourier basis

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

variable [Fintype κ] {F : ι → κ → ℂ}

variable {X : ι → ℝ} {o : κ → ℕ}

def moment (F : ι → κ → ℂ) (c : ι → ℤ) (X : ι → ℝ) (j : ℕ) :=
  applyTable F fun i => (c i:ℂ) * (X i : ℂ) ^ j

def evalExp (F : ι → κ → ℂ) (c : ι → ℤ) (X : ι → ℝ) :=
  applyTable F fun i => (c i:ℂ) * (exp (X i) : ℂ)

def vanish (F : ι → κ → ℂ) (c : ι → ℤ) (X : ι → ℝ) (o : κ → ℕ) :=
  ∀ h j, j < o h → moment F c X j h = 0

def term (F : ι → κ → ℂ) (c : ι → ℤ) (X : ι → ℝ) (B : ℝ) (o : κ → ℕ) (j : ℕ) (h : κ) :=
  (gain B (o h):ℂ) * (moment F c X j h / j.factorial)

def scaled (F : ι → κ → ℂ) (c : ι → ℤ) (X : ι → ℝ) (B : ℝ) (o : κ → ℕ) (h : κ) :=
  (gain B (o h):ℂ) * evalExp F c X h

theorem expansion_single (a z : ℂ) (u : ℝ) :
    HasSum (fun j : ℕ => (a * (u:ℂ)^j * z) / j.factorial) (a * (exp u:ℂ) * z) := by
  have s := ((Complex.hasSum_ofReal.mpr (exponential u)).mul_left a).mul_right z
  exact s.congr_fun fun j => by push_cast; ring

omit [Fintype κ] in
theorem expansion_raw (h : κ) :
    HasSum (fun j : ℕ => moment F c X j h / j.factorial) (evalExp F c X h) := by
  unfold moment evalExp applyTable
  simp_rw [Finset.sum_div]
  exact hasSum_sum
    (f := fun i (j : ℕ) => ((c i:ℂ) * (X i:ℂ)^j * F i h) / j.factorial)
    (a := fun i => (c i:ℂ) * (exp (X i):ℂ) * F i h) (fun i _ => expansion_single _ _ _)

omit [Fintype κ] in
theorem expansion (h : κ) : HasSum (fun j => term F c X B o j h) (scaled F c X B o h) :=
  (expansion_raw h).mul_left _

omit [Fintype κ] in
theorem scaled_moment (p : 0 < B) (h : κ) (j : ℕ) :
    moment F c X j h = (B ^ j:ℝ) * moment F c (fun i => X i / B) j h := by
  simp only [moment,applyTable,Finset.mul_sum,Complex.ofReal_pow,Complex.ofReal_div]
  have nz : (B:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  field_simp

end Phases
end Kummer
end FeedbackProof
end
