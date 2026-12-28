module

public import FeedbackRates.Proofs.HilbertPolar

/-!
# Paired embeddings with an arbitrary small relative translation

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

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


def jump (n : ℕ) (s : ℤ) := Complex.exp (theta * s / n)

def relative (n : ℕ) (r : ι → A) (g f : G) (s : ι → ℤ) : Prop :=
  ∀ i, included g (r i) = jump n (s i) * included f (r i)

theorem unmarked (p : 0 < n) (h : marked n t r) (i : ι) (g : G) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ included g (r i) = z * Complex.exp (t i / (n:ℂ)) := by
  obtain ⟨j,b⟩ := translate_exists p (h i).1 g
  refine ⟨primitive n ^ j.val,?_,?_⟩
  · rw [norm_pow,(is_primitive p).norm'_eq_one p.ne',one_pow]
  rw [b,(h i).2,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_natCast]

def line (x : ℝ) (s : ℤ) : ℂ := (x:ℂ) + theta * s

theorem jump_mul (n : ℕ) (s : ℤ) (x : ℝ) (z : ℂ) :
    jump n s * (z * Complex.exp (x/(n:ℂ))) = z * Complex.exp (line x s / n) := by
  rw [jump,line,add_div,Complex.exp_add]
  ring

theorem reflexive (n : ℕ) (r : ι → A) (g : G) : relative n r g g 0 := by
  intro i
  simp [jump]

theorem elementary (p : 0 < n) (h : marked n t r) (s : ι → ℤ)
    (l : relative n r g f s) (i : ι)
    (e : 0 ≤ σ) (a : exp σ * (2*‖line (t i) (s i)‖) ≤ n)
    (b : exp σ * (2*|t i|) ≤ n) (d : (B+2)*n ≤ σ*k) :
    small (conjugate (coupling n (r i) g f) 1 -
      scalarMatrix n (line (twice t i) (s i))) (k+k) (2*exp (-(B*n))) := by
  obtain ⟨z,c,y⟩ := unmarked p h i f
  have h := combine p e c a (v:=(t i:ℂ)) (by simpa using b) d
  rw [Complex.conj_ofReal,show line (t i) (s i) + (t i:ℂ) = line (twice t i) (s i)
    by unfold line twice; push_cast; ring] at h
  rwa [coupling_one,l i,y,jump_mul]

end Hilbert
end Kummer
end FeedbackProof
end
