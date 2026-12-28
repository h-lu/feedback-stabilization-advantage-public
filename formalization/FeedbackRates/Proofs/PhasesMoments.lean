module

public import FeedbackRates.Proofs.PhasesPolynomial

/-!
# Evaluation of the complex moment constraints on the real cone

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

def parameter (a : Cell) (x y : ℕ) : ℕ :=
  a 0 + a 1 * x + (a 2 + a 3 * x) * y

def tests (v : ι → ρ → ℕ) (w : ι → Cell) (c : ι → ℤ) (o : (ρ → Fin b) → ℕ) :=
  ∀ h, ∀ j x y : Fin (o h), Polynomial.cyclotomic b ℤ ∣ testPolynomial v
    (fun i => c i * (parameter (w i) x.val y.val : ℤ) ^ j.val) h

theorem from_parts {a : ι → ℂ}
    (l : ∀ j x y : Fin K, ∑ i, a i * (linear (w i) x.val y.val:ℂ)^j.val = 0)
    (p : cone t) (u : t 0 ≠ 0) (k : n < K) :
    ∑ i, a i * (coordinate t (w i):ℂ)^n = 0 := by
  have r : moments w (fun i => (a i).re) K := by
    intro j x y
    simpa only [Complex.re_sum,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re] using congrArg Complex.re (l j x y)
  have s : moments w (fun i => (a i).im) K := by
    intro j x y
    simpa only [Complex.im_sum,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add,Complex.zero_im] using congrArg Complex.im (l j x y)
  apply Complex.ext
  · simpa only [Complex.re_sum,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re] using r.at_cone p u k
  · simpa only [Complex.im_sum,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add,Complex.zero_im] using s.at_cone p u k

variable {o : (ρ → Fin b) → ℕ}

omit [DecidableEq ρ] in
theorem at_cone (u : IsPrimitiveRoot z b) (e : tests v w c o) (p : cone t) (y : t 0 ≠ 0) :
    vanish (phaseTable z (label b ∘ v)) c (coordinate t ∘ w) o := by
  intro h j k
  let a i := (c i:ℂ) * phaseTable z (label b ∘ v) i h
  have l : ∀ j x y : Fin (o h), ∑ i, a i * (linear (w i) x.val y.val:ℂ)^j.val = 0 := by
    intro j x y
    have r := evaluation u (e h j x y)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) r
    unfold a linear parameter
    push_cast
    ring
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (from_parts l p y k)
  unfold a
  simp only [Function.comp_apply]
  ring

end Phases
end Kummer
end FeedbackProof
end
