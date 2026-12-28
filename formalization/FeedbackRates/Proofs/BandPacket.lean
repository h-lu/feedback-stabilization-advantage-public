module

public import FeedbackRates.Proofs.BandRows

/-!
# One embedding for simultaneous Euclidean rank tests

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

variable [Fintype τ]

theorem common (a : G ⧸ H) [H.FiniteIndex]
    {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {Z : (i : τ) → Matrix (I i) (J i) A}
    (e : ∀ k i j, IsIntegral ℤ (Z k i j))
    (large : ∀ k g, rows (conjugate (Z k) g) B)
    (p : 0 ≤ K) (b : 0 ≤ B)
    (bound : H.index * (Fintype.card τ * B) + log 2 < δ*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i n,
      close (conjugate (Z i) g) B K n → (1-δ)*((Z i).rank:ℝ) ≤ n := by
  classical
  choose r c h using fun i => witness (Z i)
  let D := fun i => max (Z i).rank 1
  let W := fun i => (Z i).submatrix (r i) (c i)
  have l : ∀ i g, ‖included g (W i).det‖ ≤ exp (D i * B) := by
    intro i g
    rw [at_det]
    have y : rows (atPlace (W i) g) B := (large i g).restrict (r i) (c i)
    refine (uniform y).trans (Real.exp_le_exp.mpr ?_)
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) b
  obtain ⟨g,l,t⟩ := weighted a (r:=D) (fun i => lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
    (fun i => integral_det (Z:=W i) (fun _ _ => e i _ _)) h l (lt_sub_iff_add_lt.mpr bound)
  refine ⟨g,l,fun i n h => ?_⟩
  have u : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have d : 0 < δ := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) bound) p
  by_contra! f
  have w : n < (Z i).rank := by
    have : (n:ℝ) < (Z i).rank := f.trans_le (by nlinarith [Nat.cast_nonneg (α:=ℝ) (Z i).rank])
    exact_mod_cast this
  have o := t i
  rw [show D i = (Z i).rank from max_eq_left (by omega),at_det] at o
  apply o.not_ge
  obtain ⟨P,E,e,q,y,z⟩ := h.minor (r i) (c i)
  change atPlace (W i) g = _ at e
  rw [e]
  have a : P.rank+((Z i).rank-n) ≤ Fintype.card (Fin (Z i).rank) := by
    rw [Fintype.card_fin]
    omega
  refine (perturbed_volume p y z a).trans (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin,Nat.cast_sub w.le]
  linarith only [mul_le_mul_of_nonneg_right f.le p]

theorem choose (a : G ⧸ H) [H.FiniteIndex]
    {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {Z : (i : τ) → Matrix (I i) (J i) A}
    (h : ∀ i, denominator (Z i) Y)
    (large : ∀ i g, rows (conjugate (Z i) g) B)
    (p : 0 ≤ K) (b : 0 ≤ B+Y)
    (bound : H.index * (Fintype.card τ * (B+Y)) + log 2 < δ*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i n,
      close (conjugate (Z i) g) B K n → (1-δ)*((Z i).rank:ℝ) ≤ n := by
  choose u l x e using h
  let W := fun i => (u i:A) • Z i
  have R (i) : (W i).rank = (Z i).rank :=
    scale_eq (by exact_mod_cast (l i).ne') _
  have high (i g) : rows (conjugate (W i) g) (B+Y) := by
    dsimp only [W]
    rw [Estimate.clear]
    exact scaled (large i g) (by simpa using x i)
  obtain ⟨g,r,w⟩ := common a (Z:=W) (fun i _ _ => e i _ _) high p b bound
  refine ⟨g,r,fun i n f => ?_⟩
  rw [← R]
  apply w
  dsimp only [W]
  rw [Estimate.clear]
  exact f.scale (by simpa using x i)

end Band

end Kummer
end FeedbackProof
end
