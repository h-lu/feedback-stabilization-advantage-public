module

public import FeedbackRates.Proofs.BandPhases

/-!
# Transfer from signed products of radicals to short real polynomials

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

variable [Fintype ι] {a : ι → ℤ} {s : Finset X} {w : X → ι → ℤ}

def sampled (r : ι → A) (w : X → ι → ℤ) (x : X) := powers r (w x)

def localModel (n : ℕ) (t : ι → ℝ) (r : ι → A) (w : X → ι → ℤ) (k : ℕ) (g : G) (x : X) :=
  root r g (w x) * (trunc k (value n t (w x)) : ℂ)

theorem taylor [DecidableEq X] (p : 0 < n) (e : marked n t r) (h : height t C)
    (b : ∀ x ∉ s, short n D (w x)) (g : G) (v : 0 ≤ σ) (l : K + exp σ * (D*C) ≤ σ*k) :
    replaces (sampled r w) s g (localModel n t r w k g) (D*C) K := by
  intro x i
  have q := height.bound p h (b x i)
  constructor
  · rw [localModel,norm_mul,root_norm p e,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (trunc_bound _ _).trans (Real.exp_le_exp.mpr q)
  rw [sampled,localModel,image e,← mul_sub,norm_mul,root_norm p e,one_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  refine (trunc_tail v _ _).trans (Real.exp_le_exp.mpr ?_)
  have v := h.1
  linarith only [l,mul_le_mul_of_nonneg_left q (Real.exp_pos σ).le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) v]

variable [Fintype X] [DecidableEq X] [Fintype τ]
  {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem compare (a : G ⧸ H) [H.FiniteIndex]
    {Z : (i : τ) → Probe X (I i) (J i)}
    {W : τ → X → ι → ℤ} {T : τ → Finset X}
    (p : 0 < n) (e : marked n t r) (h : height t C)
    (b : ∀ i x, x ∉ T i → short n D (W i x))
    (y : ∀ i, (Z i).bounded B)
    (v : 0 ≤ K) (c : 0 ≤ B) (s : 0 ≤ σ)
    (l : K + exp σ * (D*C) ≤ σ*k)
    (limit : H.index * (Fintype.card τ * (4*B+2*(D*C)+1)) + log 2 < δ*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i,
      (1-δ)*(((Z i).apply (sampled r (W i))).rank:ℝ) ≤
        ((Z i).view g (localModel n t r (W i) k g)).rank + 2*((T i).card:ℝ) := by
  obtain ⟨g,o,u⟩ := transfer a y (fun i => pay p e h (b i)) v
    (mul_nonneg (Nat.cast_nonneg _) h.1) c limit
  exact ⟨g,o,fun i => u i _ (taylor p e h (b i) g s l)⟩

end Band

end Kummer
end FeedbackProof
end
