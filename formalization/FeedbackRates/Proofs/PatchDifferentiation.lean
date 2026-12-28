module

public import FeedbackRates.Proofs.PatchWeighted

/-!
# Extracting bivariate moments by differentiating a one-parameter identity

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

variable {a b : ι → ℝ}

theorem differentiate {j k : ℕ}
    (h : ∀ x : ℝ, ∑ i, c i * b i ^ j * (a i + b i*x)^(k+1) = 0)
    (x : ℝ) : ∑ i, c i * b i ^ (j+1) * (a i + b i*x)^k = 0 := by
  have d : HasDerivAt (fun y : ℝ => ∑ i, c i * b i ^ j * (a i + b i*y)^(k+1))
      (∑ i, ((k:ℝ)+1) * (c i * b i^(j+1) * (a i+b i*x)^k)) x := by
    apply HasDerivAt.fun_sum
    intro i _
    have v := ((((hasDerivAt_id' x).const_mul (b i)).const_add (a i)).pow (k+1)).const_mul
      (c i * b i ^ j)
    convert v using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    ring
  rw [show (fun y : ℝ => ∑ i, c i * b i ^ j * (a i + b i*y)^(k+1)) = fun _ => 0
    from funext h,← Finset.mul_sum] at d
  exact (mul_eq_zero.mp (d.unique (hasDerivAt_const _ _))).resolve_left (by positivity)

theorem differentiate_many {j k : ℕ}
    (h : ∀ x : ℝ, ∑ i, c i * (a i + b i*x)^(j+k) = 0)
    (x : ℝ) : ∑ i, c i * b i ^ j * (a i + b i*x)^k = 0 := by
  induction j generalizing k x with
  | zero => simpa using h x
  | succ j ih =>
    apply differentiate _ x
    exact ih (k:=k+1) (by rwa [show j+(k+1) = j+1+k by omega])

theorem components {j k : ℕ}
    (h : ∀ x : ℝ, ∑ i, c i * (a i + b i*x)^(j+k) = 0) :
    ∑ i, c i * b i ^ j * a i ^ k = 0 := by
  simpa using differentiate_many h 0

end LogMatrix.Patch
end FeedbackProof
end
