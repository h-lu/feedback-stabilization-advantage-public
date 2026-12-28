module

public import FeedbackRates.Proofs.BandSupport

/-!
# Simultaneous rank transfer away from a small set of coordinates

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

variable [Fintype X] [DecidableEq X]

def payable (f : X → A) (s : Finset X) (B : ℝ) :=
  denominator (diagonal (cut s f)) B ∧ ∀ g x, x ∉ s → ‖included g (f x)‖ ≤ exp B

variable {s : Finset X} {f : X → A} {g : G} {u : X → ℂ}

omit [Fintype X] in
theorem payable.bound (h : payable f s B) (g : G) (x : X) :
    ‖included g (cut s f x)‖ ≤ exp B := by
  by_cases p : x ∈ s
  · simp only [cut,p,ite_true,map_zero,norm_zero]
    exact (Real.exp_pos _).le
  rw [cut_value _ _ _ p]
  exact h.2 _ _ p

def replaces (f : X → A) (s : Finset X) (g : G) (u : X → ℂ) (B K : ℝ) :=
  ∀ x, x ∉ s → ‖u x‖ ≤ exp B ∧ ‖included g (f x) - u x‖ ≤ exp (B-K)

omit [Fintype X] in
theorem replaces.bound (h : replaces f s g u B K) (x : X) :
    ‖cut s u x‖ ≤ exp B ∧ ‖included g (cut s f x) - cut s u x‖ ≤ exp (B-K) := by
  by_cases p : x ∈ s
  · simp only [cut,p,ite_true,map_zero,sub_zero,norm_zero]
    exact ⟨(Real.exp_pos _).le,(Real.exp_pos _).le⟩
  rw [cut_value _ _ _ p,cut_value _ _ _ p]
  exact h x p

omit [Fintype X] [DecidableEq X] in
theorem combine_indices {i j k l : ℕ} (d : 0 ≤ δ)
    (a : i ≤ j+l) (b : (1-δ)*(j:ℝ) ≤ k) (c : k ≤ m+l) :
    (1-δ)*(i:ℝ) ≤ m + 2*(l:ℝ) := by
  rcases le_total 1 δ with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (Nat.cast_nonneg _)).trans (by positivity)
  have p : (i:ℝ) ≤ j+(l:ℝ) := by exact_mod_cast a
  have q : (k:ℝ) ≤ m+(l:ℝ) := by exact_mod_cast c
  nlinarith [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr h),Nat.cast_nonneg (α:=ℝ) l]

variable [Fintype τ] {I J : τ → Type}
  [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem transfer (a : G ⧸ H) [H.FiniteIndex]
    {Z : (i : τ) → Probe X (I i) (J i)}
    {F : τ → X → A} {T : τ → Finset X}
    (h : ∀ i, (Z i).bounded C) (y : ∀ i, payable (F i) (T i) B)
    (p : 0 ≤ K) (b : 0 ≤ B) (c : 0 ≤ C)
    (limit : H.index * (Fintype.card τ * (4*C+2*B+1)) + log 2 < δ*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i (u : X → ℂ), replaces (F i) (T i) g u B K →
      (1-δ)*(((Z i).apply (F i)).rank:ℝ) ≤ ((Z i).view g u).rank + 2*((T i).card:ℝ) := by
  have v : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have d := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) limit) p
  rw [show 4*C+2*B+1 = C+B+1+(3*C+B) by ring] at limit
  let W := fun i => (Z i).apply (cut (T i) (F i))
  have q (i g) : rows (conjugate (W i) g) (C+B+1) := by
    dsimp only [W]
    rw [Probe.read]
    exact (h i).view b ((y i).bound g) g
  obtain ⟨g,e,t⟩ := Band.choose a (Z:=W) (fun i => (h i).read (y i).1) q p
    (by positivity) limit
  refine ⟨g,e,fun i u p => ?_⟩
  apply combine_indices d.le ((Z i).loss (T i) (F i)) _ ((Z i).loss_at g (T i) u)
  apply t i
  rw [Probe.read]
  exact (h i).close b (fun x => (p.bound x).1) (fun x => (p.bound x).2) g

end Band

end Kummer
end FeedbackProof
end
